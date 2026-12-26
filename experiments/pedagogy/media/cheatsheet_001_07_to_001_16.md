# Cheat Sheet: Lesson 1 (Sections 1.07–1.16)

## The Triangle as Closure Engine

---

## 1. Rigidity

**Square has 1 DOF** (wobbles)
**Add diagonal → rigid** (two triangles)

```
A ——— B        A ——— B
|     |   →    |\    |    ← Now rigid!
|     |        | \   |
D ——— C        D ——— C
```

**General formula (Maxwell count):**
$$\text{DOF} = 2n - e - 3$$

*(Necessary condition — actual rigidity requires graph structure check)*

---

## 2. Triangle Inequality (Euclidean Embeddability)

$$a + b > c, \quad b + c > a, \quad c + a > b$$

| Condition | Meaning |
|-----------|---------|
| b < a + c | Valid triangle |
| b = a + c | Degenerate (line) |
| b > a + c | Impossible |

---

## 3. Law of Cosines (Angle from Edges)

$$\cos\theta_B = \frac{a^2 + c^2 - b^2}{2ac}$$

where a, c meet at vertex B; b is opposite.

**Key insight:** Angles are computed, not measured.

---

## 4. Dot Product (Alignment)

$$\mathbf{u} \cdot \mathbf{v} = |\mathbf{u}||\mathbf{v}|\cos\theta$$

| Value | Angle | Meaning |
|-------|-------|---------|
| > 0 | Acute | Vectors cooperate |
| = 0 | Right | Orthogonal (independent) |
| < 0 | Obtuse | Vectors oppose |

---

## 5. Cross Product (Area)

$$|\mathbf{u} \times \mathbf{v}| = |\mathbf{u}||\mathbf{v}|\sin\theta$$

**Triangle area:**
$$\text{Area} = \frac{1}{2}ac\sin\theta$$

**Heron's formula (from edges only):**
$$s = \frac{a+b+c}{2}$$
$$\text{Area} = \sqrt{s(s-a)(s-b)(s-c)}$$

---

## 6. Angle Sum Test (Flatness)

| Geometry | Angle Sum | Curvature |
|----------|-----------|-----------|
| Flat (Euclidean) | = π (180°) | Zero |
| Sphere | > π | Positive |
| Saddle | < π | Negative |

**Gaussian curvature (small triangles):**
$$K \approx \frac{(\theta_A + \theta_B + \theta_C) - \pi}{\text{Area}}$$

---

## 7. Informational Closure

**Triangle (CLOSED):**
- Input: 3 edge lengths
- Output: All angles, area, shape (up to reflection)
- No ambiguity

**Quadrilateral (NOT CLOSED):**
- Input: 4 edge lengths
- Output: ??? (infinitely many shapes)
- Ambiguous

---

## Quick Reference Table

| Concept | Formula/Rule |
|---------|--------------|
| Rigidity DOF | 2n - e - 3 |
| Triangle inequality | a + b > c (all pairs) |
| Angle from edges | cos θ = (adj² + adj² - opp²) / (2·adj·adj) |
| Dot product | u·v = \|u\|\|v\| cos θ |
| Cross product | \|u×v\| = \|u\|\|v\| sin θ |
| Triangle area | ½ ac sin θ  OR  √[s(s-a)(s-b)(s-c)] |
| Flatness test | θ_A + θ_B + θ_C = π |

---

## The One-Liner Summary

> **The triangle is the minimal closed rigid structure — 3 edges determine everything, with nothing left over and nothing ambiguous.**
