---
name: latex-rendering
description: LaTeX math rendering in web applications (WordPress, Hugo, Obsidian). MathJax and KaTeX configuration, syntax validation, and cross-platform compatibility. Use for STEM content with equations, academic papers, and technical documentation. Triggers on "LaTeX", "math", "equation", "MathJax", "KaTeX", "formula".
tags: [LaTeX, MathJax, KaTeX, Math, STEM, Equations, Rendering]
---

# LaTeX Rendering

Render mathematical formulas across web platforms using LaTeX syntax with MathJax or KaTeX.

## When to Use

- STEM content with mathematical equations
- Academic papers and technical documentation
- Blog posts with physics/math content
- Validating LaTeX syntax before publishing

## Triggers

LaTeX, math, equation, MathJax, KaTeX, formula, render, notation

## 1. Basic Syntax

### Inline vs Block

```markdown
Inline: The equation $E = mc^2$ appears within text.

Block (centered, display-style):
$$
\int_0^{\infty} e^{-x^2} dx = \frac{\sqrt{\pi}}{2}
$$
```

- **Inline** (`$...$`): Compact, flows with paragraph
- **Block** (`$$...$$`): Larger, centered, multi-line capable

## 2. MathJax Configuration

### For WordPress (in theme functions.php)

```php
function enqueue_mathjax() {
    wp_enqueue_script(
        'mathjax',
        'https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js',
        [],
        '3.0',
        true
    );
}
add_action('wp_enqueue_scripts', 'enqueue_mathjax');

function mathjax_config() {
    ?>
    <script>
    window.MathJax = {
        tex: {
            inlineMath: [['$', '$'], ['\\(', '\\)']],
            displayMath: [['$$', '$$'], ['\\[', '\\]']],
            processEscapes: true,
            processEnvironments: true
        },
        options: {
            skipHtmlTags: ['script', 'noscript', 'style', 'textarea', 'pre', 'code']
        }
    };
    </script>
    <?php
}
add_action('wp_head', 'mathjax_config', 1);
```

### For HTML Pages

```html
<script>
window.MathJax = {
    tex: {
        inlineMath: [['$', '$'], ['\\(', '\\)']],
        displayMath: [['$$', '$$'], ['\\[', '\\]']]
    }
};
</script>
<script src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js" async></script>
```

### For Hugo

In `config.toml`:

```toml
[markup]
  [markup.goldmark]
    [markup.goldmark.renderer]
      unsafe = true
```

In layout `head.html`:

```html
{{ if .Params.math }}
<script src="https://cdn.jsdelivr.net/npm/mathjax@3/es5/tex-mml-chtml.js" async></script>
{{ end }}
```

## 3. Essential LaTeX Commands

### Fractions and Roots

```latex
\frac{a}{b}       % Standard fraction
\sqrt{x}          % Square root
\sqrt[n]{x}       % n-th root
\binom{n}{k}      % Binomial coefficient
```

### Subscripts and Superscripts

```latex
x^2               % Superscript
x_1               % Subscript
x_i^2             % Both
x^{10}            % Multi-character (use braces)
```

### Greek Letters

| Lowercase | | Uppercase | |
|-----------|--------|-----------|--------|
| `\alpha` α | `\beta` β | `\Gamma` Γ | `\Delta` Δ |
| `\gamma` γ | `\delta` δ | `\Theta` Θ | `\Lambda` Λ |
| `\epsilon` ε | `\theta` θ | `\Sigma` Σ | `\Phi` Φ |
| `\lambda` λ | `\mu` μ | `\Psi` Ψ | `\Omega` Ω |
| `\pi` π | `\sigma` σ | | |
| `\phi` φ | `\omega` ω | | |

### Common Operators

| Symbol | Syntax | Description |
|--------|--------|-------------|
| ≤ | `\leq` | Less or equal |
| ≥ | `\geq` | Greater or equal |
| ≠ | `\neq` | Not equal |
| ≈ | `\approx` | Approximately |
| ∈ | `\in` | Element of |
| ∞ | `\infty` | Infinity |
| ∂ | `\partial` | Partial derivative |
| ∇ | `\nabla` | Nabla/gradient |
| ∑ | `\sum` | Summation |
| ∫ | `\int` | Integral |
| ∏ | `\prod` | Product |

### Big Operators with Limits

```latex
$$\sum_{i=1}^{n} x_i$$
$$\int_0^{\infty} e^{-x} dx$$
$$\prod_{k=1}^{N} k$$
$$\lim_{x \to 0} \frac{\sin x}{x}$$
```

### Matrices

```latex
$$\begin{pmatrix} a & b \\ c & d \end{pmatrix}$$
$$\begin{bmatrix} 1 & 2 \\ 3 & 4 \end{bmatrix}$$
$$\begin{vmatrix} a & b \\ c & d \end{vmatrix}$$
```

## 4. Physics Formulas (Common in Blog)

### Thermodynamics

```latex
$$S = k_B \ln W$$                              % Boltzmann entropy
$$\frac{1}{T} = \frac{\partial S}{\partial E}$$ % Temperature
$$E_{\text{bit}} = k_B T \ln 2$$               % Landauer limit
```

### Quantum Mechanics

```latex
$$|\psi\rangle = \alpha|0\rangle + \beta|1\rangle$$  % Qubit state
$$i\hbar\frac{d|\psi\rangle}{dt} = H|\psi\rangle$$   % Schrödinger
$$H = -\sum_{i} p_i \log_2 p_i$$                     % Shannon entropy
```

### Information Theory

```latex
$$H = -\sum_{i} p_i \log_2 p_i$$    % Shannon entropy
$$I(X;Y) = H(X) - H(X|Y)$$          % Mutual information
$$C = B \log_2(1 + S/N)$$           % Shannon capacity
```

## 5. Common Issues and Fixes

### Issue: Underscores in WordPress

WordPress may interpret `_` as emphasis. Escape them:

```latex
E_{\text{bit}}  →  E\_{\text{bit}}
```

### Issue: Backslash Escaping

In some contexts, double backslashes get collapsed:

```latex
\\frac → \frac  (may fail)
```

Solution: Use raw strings in Python, or `\\\\` in JSON.

### Issue: `\text{}` Not Working

The `\text{}` command requires amsmath. Either:

1. Use MathJax 3 (includes it by default)
2. Or use `\mathrm{}` instead

### Issue: Display Math in Paragraphs

Ensure blank lines around `$$...$$`:

```markdown
Some text.

$$E = mc^2$$

More text.
```

## 6. Validation Checklist

Before publishing LaTeX content:

1. ✅ **Balanced delimiters**: Every `{` has `}`
2. ✅ **Proper braces**: Multi-char subscripts use `x_{12}` not `x_12`
3. ✅ **Command spelling**: `\alpha` not `\aplha`
4. ✅ **Environment matching**: `\begin{pmatrix}` ... `\end{pmatrix}`
5. ✅ **Escaped special chars**: `\_` for literal underscore
6. ✅ **Test in target platform**: Preview before publish

## 7. Quick Reference

### Font Styles

| Style | Command | Result |
|-------|---------|--------|
| Bold | `\mathbf{x}` | **x** |
| Roman | `\mathrm{d}x` | dx |
| Text | `\text{if}` | if |
| Blackboard | `\mathbb{R}` | ℝ |
| Calligraphic | `\mathcal{L}` | ℒ |

### Spacing

| Command | Size |
|---------|------|
| `\,` | thin space |
| `\;` | thick space |
| `\quad` | 1 em |
| `\qquad` | 2 em |

### Delimiters (auto-sizing)

```latex
\left( \frac{a}{b} \right)
\left[ \sum_{i=1}^n \right]
\left\{ x : x > 0 \right\}
\left\langle \psi \right\rangle
```

## References

- [MathJax Documentation](https://docs.mathjax.org/en/latest/)
- [KaTeX Supported Functions](https://katex.org/docs/supported.html)
- [LaTeX Math Symbols (Overleaf)](https://www.overleaf.com/learn/latex/Mathematical_expressions)
- [.anomalon/skills/_archived/mathjax-rendering/reference.md](.anomalon/skills/_archived/mathjax-rendering/reference.md)
