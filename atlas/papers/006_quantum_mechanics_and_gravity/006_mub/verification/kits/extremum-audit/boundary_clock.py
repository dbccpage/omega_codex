"""A T0 symmetry sends an alpha=1 Hadamard column outside its 18 rays."""
import argparse
import hashlib
from pathlib import Path
from zipfile import ZipFile


def check(archive):
    with ZipFile(archive) as z:
        name, = [k for k in z.namelist() if k.endswith("/boundary/local_boundary.py")]
        if hashlib.sha256(z.read(name)).hexdigest() != "fe3bb31a0609b1a786b6b23407439fb884ee88d9f21145380edf7b07dcf5ceb6":
            raise ValueError("wrong family-boundary basis source")
    # Exponents in Z/12. local_boundary.basis uses a=(1,1,-i) and c=(1,1,-1).
    a,c=(0,0,9),(0,0,6)
    h=lambda r,j:(a if j<3 else c)[(j-r)%3]
    h_ratios={(h(1,j)-h(0,j))%12 for j in range(6)}
    third_ratios={4*(j%3) for j in range(6)}
    # D = I_2 tensor diag(1,omega,omega^2) multiplies the second coordinate by omega.
    image=(h(1,0)-h(0,0)+4)%12
    if image in h_ratios|third_ratios or image!=1:
        raise ValueError("claimed obstruction failed")
    # All six entries of the source column are nonzero, ruling out standard basis rays.
    return {"phase_order":12,"image_second_to_first":image,
            "boundary_H_ratios":sorted(h_ratios),"boundary_third_ratios":sorted(third_ratios)}


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("archive",type=Path)
    print(check(parser.parse_args().archive))
