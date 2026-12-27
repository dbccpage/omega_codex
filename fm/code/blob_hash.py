"""Git blob object ids.

`git_blob_sha1` is the id `git hash-object` assigns to a byte string: the
SHA-1 of the header `blob <length>` and a NUL byte, followed by the bytes.
Two check scripts previously open-coded this formula; it lives here once.
"""
import hashlib


def git_blob_sha1(data: bytes) -> str:
    return hashlib.sha1(b"blob %d\x00" % len(data) + data).hexdigest()
