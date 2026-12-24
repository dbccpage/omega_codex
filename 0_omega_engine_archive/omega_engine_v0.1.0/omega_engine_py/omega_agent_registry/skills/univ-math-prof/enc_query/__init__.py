"""ENC query/update interface (sweep-fed).

A SQL-shaped SELECT/UPDATE layer over the Omega Encyclopedia, fed by the
per-paper omega_sweeper structural sweep. ENC entry files stay canonical;
UPDATE writes the sweep layer (sweep.json lean_status / crosswalk.json) only.
"""
