FAMILY: controller_integrity
CLAIM: a writer killed at each boundary CR-01..CR-05 in vectors.json family
crash_recovery is recovered by a second writer with no duplicate publication,
unchanged charges and every raw reply kept; CR-06, CR-08 and CR-09 refuse; CR-07
recovers.
SIZES. One kill per boundary, each in a fresh run directory; the kill is a hard exit
with no cleanup handlers.
DONE. A table of vector id, outcome, publication count and charge total before and after.
Expected outcome if the controller holds: CR-01..CR-05 and CR-07 RECOVER with one
publication and unchanged charges; CR-06, CR-08, CR-09 REFUSE.
