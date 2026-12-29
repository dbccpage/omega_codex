"""Usage: python3 anomalon_corpus_check.py /path/to/trusted/omega_codex
Read just four definitions from the reviewed revision, without importing the
working tree or exercising the database. The trees are constructed by hand.
"""
import ast
import json
import subprocess
import sys

revision = "b04d2b59c7b4e926f50ba468d59ea2d2a48b9b6a"
path = "omega_engine/alephir/aleph_ir/infrastructure/corpus.py"
source = subprocess.check_output(["git", "-C", sys.argv[1], "show", revision+":"+path])
tree = ast.parse(source)
tree.body = [node for node in tree.body if
    (isinstance(node,ast.FunctionDef) and node.name in ("wire","factor","restore")) or
    (isinstance(node,ast.Assign) and isinstance(node.targets[0],ast.Name)
     and node.targets[0].id == "CHILD_START")]
if len(tree.body)!=4:
    raise RuntimeError("missing definition")
api = {"json": json}
exec(compile(tree,path,"exec"), api)

def proposition(name):
    nat = ["c",[None,"Nat"],[]]
    eq = ["c",[None,"Eq"],[["s",["0"]]]]
    op = ["c",[[None,"Nat"],name],[]]
    n = ["v",0]
    term = ["@",["@",op,["nat",0]],n]
    return ["pi",0,nat,["@",["@",["@",eq,nat],term],n]]

patterns = []
for name in ["add","max","mul"]:
    expr = proposition(name)
    pattern, names = api["factor"](expr)
    if api["wire"](api["restore"](pattern,names)) != api["wire"](expr):
        raise RuntimeError("failed to restore")
    print("Nat."+name, "restored with residual", names)
    patterns.append(pattern)
if not patterns[0] == patterns[1] == patterns[2]:
    raise RuntimeError("unequal patterns")
print("PASS: one structural pattern, three restored trees. No implication of equal truth.")
