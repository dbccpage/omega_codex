//! Exercise the common link policy with ordinary in-tree targets.

use std::{fs, io, os::unix::fs::symlink, path::Path};

pub(super) fn check(scan: impl Fn(&Path) -> io::Result<()>) {
    let root = std::env::temp_dir().join(format!("omega-scan-links-{}", std::process::id()));
    fs::create_dir(&root).unwrap();
    fs::create_dir(root.join("nested")).unwrap();
    fs::write(root.join("one.rs"), "pub fn one() {}").unwrap();
    scan(&root).unwrap();
    for (target, link) in [("nested", "nested_alias"), ("one.rs", "alias.rs")] {
        let path = root.join(link);
        symlink(target, &path).unwrap();
        assert_eq!(scan(&root).unwrap_err().kind(), io::ErrorKind::InvalidInput);
        fs::remove_file(path).unwrap();
    }
    fs::remove_dir_all(root).unwrap();
}
