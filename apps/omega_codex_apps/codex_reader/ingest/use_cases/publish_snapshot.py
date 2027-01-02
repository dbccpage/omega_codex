"""Use case: Publish a SnapshotBundle to Postgres and upload cited blobs + wall posters."""

from __future__ import annotations

from dataclasses import dataclass

from ..domain.entities import SnapshotBundle
from ..domain.errors import ReaderIngestError
from ..domain.ports import BlobStorePort, GitSourcePort, SnapshotRepositoryPort
from ..domain.result import Err, Ok, Result


@dataclass(frozen=True)
class PublishReceipt:
    snapshot_id: int
    revision: str
    uploaded_blobs: int
    omitted_blobs: int
    uploaded_wall_assets: int


class PublishSnapshotUseCase:
    """Uploads eligible blobs & wall assets first, then commits Postgres snapshot atomically."""

    def __init__(
        self,
        git_source: GitSourcePort,
        blob_store: BlobStorePort,
        repository: SnapshotRepositoryPort,
    ) -> None:
        self._git = git_source
        self._blob_store = blob_store
        self._repo = repository

    def execute(self, bundle: SnapshotBundle) -> Result[PublishReceipt, ReaderIngestError]:
        blob_items: list[tuple[str, bytes, str]] = []
        omitted_blobs = 0
        for blob in bundle.blobs:
            if blob.body_omitted or not blob.storage_key:
                omitted_blobs += 1
                continue
            raw_res = self._git.read_blob(blob.git_blob)
            if raw_res.is_err():
                return Err(raw_res.error)
            blob_items.append((blob.storage_key, raw_res.value, blob.content_type))

        blob_put = self._blob_store.put_objects(blob_items)
        if blob_put.is_err():
            return Err(blob_put.error)
        uploaded_blobs = blob_put.value

        wall_items: list[tuple[str, bytes, str]] = []
        for asset in bundle.wall_assets:
            raw_res = self._git.read_file(bundle.revision, asset.source_path)
            if raw_res.is_err():
                return Err(raw_res.error)
            wall_items.append((asset.storage_key, raw_res.value, asset.media_type))

        wall_put = self._blob_store.put_objects(wall_items)
        if wall_put.is_err():
            return Err(wall_put.error)
        uploaded_walls = wall_put.value

        pub_res = self._repo.publish_snapshot(bundle)
        if pub_res.is_err():
            return Err(pub_res.error)

        return Ok(
            PublishReceipt(
                snapshot_id=pub_res.value,
                revision=bundle.revision.sha,
                uploaded_blobs=uploaded_blobs,
                omitted_blobs=omitted_blobs,
                uploaded_wall_assets=uploaded_walls,
            )
        )
