# Registered modules

Lean modules that the default Lake build checked before they had a node in
`dag/derivation_dag.json`. Each subfolder holds the receipt (`lean.json`) of one module,
written by `check_primitive_difference --module M --receipt PATH`, and a README naming its
node. The nodes are DER-9707 to DER-9710, DER-9719 and DER-9720.
