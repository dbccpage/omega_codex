"""Bind a local benchmark binary to unchanged tracked Rust/build inputs."""
import json
import os
from pathlib import Path
import subprocess
from prepare import atomic_write, canonical, regular_bytes, sha


SCOPES = ['omega_engine/crates_rs', 'omega_engine_governance/contracts',
          'omega_engine_governance/anomalon_councils/documentation',
          'omega_engine_ppo/rust_crates/RECEIPT.txt',
          'omega_engine_pfp/infrastructure/yaml',
          'omega_engine_epistemic_immune_system/antibodies',
          'omega_engine_epistemic_immune_system/antiskills',
          'omega_engine_woland/the_master_and_margarita/scene_plans']


def inputs(repository):
    names = subprocess.check_output(['git', 'ls-files', '--cached', '--others', '--exclude-standard', '-z', '--', *SCOPES], cwd=repository).decode().split('\0')
    return {name: sha(regular_bytes(repository/name)) for name in names if name}


def build(repository, receipt, target_directory=None):
    repository = Path(repository).resolve()
    target_directory = Path(target_directory).resolve() if target_directory else repository/'omega_engine/crates_rs/target/ab_workbench'
    before = inputs(repository)
    patch = subprocess.check_output(['git', 'diff', '--binary', 'HEAD', '--', *SCOPES], cwd=repository)
    env = dict(os.environ, CARGO_INCREMENTAL='0', CARGO_BUILD_JOBS='2', CARGO_PROFILE_DEV_DEBUG='0')
    subprocess.run(['cargo', 'build', '--locked', '--offline', '-p', 'omega_prompt_workbench', '--bin', 'ab_workbench', '--target-dir', str(target_directory)], cwd=repository/'omega_engine/crates_rs', env=env, check=True)
    after = inputs(repository)
    if before != after:
        raise ValueError('build inputs changed during compilation; no paid dispatch admitted')
    binary = target_directory/'debug/ab_workbench.exe'
    result = dict(target_directory=str(target_directory), source_commit=subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=repository, text=True).strip(), input_sha256=after, binary_sha256=sha(regular_bytes(binary)),
                  dirty_patch=patch.decode(), rustc=subprocess.check_output(['rustc', '-Vv'], text=True), cargo=subprocess.check_output(['cargo', '-V'], text=True), unchanged_during_build=True,
                  scope='Tracked and nonignored untracked scoped source/build inputs checked before and after Cargo; compiler registry dependencies and OS remain external, not certified.')
    atomic_write(receipt, canonical(result)+b'\n')
    print(json.dumps(dict(tracked_inputs=len(after), dirty_patch_present=bool(patch), unchanged_during_build=True, binary_sha256=result['binary_sha256'])))


if __name__ == '__main__':
    import argparse
    p = argparse.ArgumentParser(); p.add_argument('repository', type=Path); p.add_argument('receipt', type=Path); p.add_argument('--target-dir', type=Path); a = p.parse_args(); build(a.repository, a.receipt, a.target_dir)
