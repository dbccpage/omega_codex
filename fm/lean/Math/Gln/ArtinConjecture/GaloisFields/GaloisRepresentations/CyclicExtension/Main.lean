import Gln.ArtinConjecture.GaloisFields.Statements.GaloisFamilies.CyclicExtension
set_option autoImplicit false

theorem ArtinGalois.ReciprocityTheoremAssembly.n_R0_2_holds : ArtinGalois.ReciprocityTheoremAssembly.N_R0_2 := by
  unfold ArtinGalois.ReciprocityTheoremAssembly.N_R0_2
  intro hA hFs hF h141 h142alg h152a h152b hCh h112 hrep h113 hpull hEq h0 hT h1w h2 h3a h151a h151 h152 h153
    p _ W hL hC hD
  have one : ∀ s : ArtinGalois.ReciprocityTheoremAssembly.CyclicExtensionSetting W, s.One := fun s =>
    let e := hEq hA.1 p W hL s
    let x1 := h1w hA h141 p W hL s e
    h151a hA h113 p W hL s hC e (hT hA hFs hF p W hL s) (h2 hA hrep h142alg p W hL s x1)
      (hD s (h3a hA p W hL s x1))
  exact h153 hA h113 p W hL
    (h152 hA h152a h152b h112 hCh p W hL (h151 hA h113 hEq h0 hrep hpull p W hL one))
