-- Each row binds a signature to a history, participant and proposal version.
WITH signed(history, person, version) AS (
    VALUES ('A','Alice','p'), ('A','Alice','q'), ('A','Bob','p'),
           ('A','Bob','r'), ('A','Liv','p'),    ('A','Liv','s'),
           ('B','Alice','p'), ('B','Alice','q'), ('B','Bob','p'),
           ('B','Bob','r'), ('B','Liv','q'),    ('B','Liv','r')
),
eligible AS (
    SELECT history, version
    FROM signed
    GROUP BY history, version
    HAVING COUNT(DISTINCT person) = 3
)
SELECT h.history, e.version
FROM (SELECT DISTINCT history FROM signed) AS h
LEFT JOIN eligible AS e ON h.history = e.history
ORDER BY h.history, e.version;
