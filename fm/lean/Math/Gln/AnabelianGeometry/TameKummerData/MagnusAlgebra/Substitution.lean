import Gln.AnabelianGeometry.TameKummerData.MagnusAlgebra.SubstitutionComposition

namespace TameKummerData

noncomputable section

open NoncommPadicPowerSeries S6Cusps

namespace NoncommPadicPowerSeries

variable {p : ℕ} [Fact p.Prime] {ι κ μ : Type} [Fintype ι] [Fintype κ]

theorem ncSeries_subst_add (img : ι → NoncommPadicPowerSeries p κ) (f g : NoncommPadicPowerSeries p ι) :
    subst img (add f g) = add (subst img f) (subst img g) :=
  ncSeries_subst_add_aux img f g
theorem ncSeries_subst_smul (img : ι → NoncommPadicPowerSeries p κ) (a : ℤ_[p]) (f : NoncommPadicPowerSeries p ι) :
    subst img (smul a f) = smul a (subst img f) :=
  ncSeries_subst_smul_aux img a f
theorem ncSeries_subst_neg (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) :
    subst img (neg f) = neg (subst img f) :=
  ncSeries_subst_neg_aux img f
theorem ncSeries_subst_one (img : ι → NoncommPadicPowerSeries p κ) : subst img (one : NoncommPadicPowerSeries p ι) = one :=
  magnusSubst_one img
theorem ncSeries_subst_mul (img : ι → NoncommPadicPowerSeries p κ) (f g : NoncommPadicPowerSeries p ι) :
    subst img (mul f g) = mul (subst img f) (subst img g) :=
  ncSeries_subst_mul_aux img f g
theorem ncSeries_subst_gen [DecidableEq ι] (img : ι → NoncommPadicPowerSeries p κ) (c : ι) (h : img c [] = 1) :
    subst img (gen c) = img c :=
  ncSeries_subst_gen_aux img c h
theorem ncSeries_subst_inv (img : ι → NoncommPadicPowerSeries p κ) {f : NoncommPadicPowerSeries p ι} (hf : f [] = 1) :
    subst img (inv f) = inv (subst img f) :=
  subst_inv img hf
theorem subst_padicIntPow (img : ι → NoncommPadicPowerSeries p κ) {g : NoncommPadicPowerSeries p ι} (hg : g [] = 1) (a : ℤ_[p]) :
    subst img (padicIntPow g a) = padicIntPow (subst img g) a :=
  subst_padicIntPow₂ img hg a
theorem ncSeries_subst_apply_nil (img : ι → NoncommPadicPowerSeries p κ) (f : NoncommPadicPowerSeries p ι) : subst img f [] = f [] :=
  ncSeries_subst_apply_nil_aux img f
theorem ncSeries_subst_id [DecidableEq ι] (f : NoncommPadicPowerSeries p ι) : subst (gen (p := p)) f = f :=
  subst_gen_eq_self f
theorem ncSeries_subst_subst (img1 : ι → NoncommPadicPowerSeries p κ) (img2 : κ → NoncommPadicPowerSeries p μ) (f : NoncommPadicPowerSeries p ι) :
    subst img2 (subst img1 f) = subst (fun c => subst img2 (img1 c)) f :=
  subst_subst₂ img1 img2 f
theorem ncSeries_subst_ext [DecidableEq ι] {img img' : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c [] = 1)
    (h' : ∀ c, img' c [] = 1) (he : ∀ c, subst img (gen c) = subst img' (gen c)) :
    subst img = subst img' :=
  subst_ext_gen h h' he
theorem ncSeries_eqUpTo_subst (img : ι → NoncommPadicPowerSeries p κ) {n : ℕ} {f g : NoncommPadicPowerSeries p ι} (h : tEqUpTo n f g) :
    tEqUpTo n (subst img f) (subst img g) :=
  ncSeries_eqUpTo_subst_aux img h
theorem subst_mem_freeProP [DecidableEq ι] [DecidableEq κ] {img : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c ∈ F p κ)
    {f : NoncommPadicPowerSeries p ι} (hf : f ∈ F p ι) : subst img f ∈ F p κ :=
  magnusSubst_mem_freeProP h hf
theorem subst_mem_lowerCentral [DecidableEq ι] [DecidableEq κ] {img : ι → NoncommPadicPowerSeries p κ} (h : ∀ c, img c ∈ F p κ)
    {j : ℕ} {f : NoncommPadicPowerSeries p ι} (hf : f ∈ gam p ι j) : subst img f ∈ gam p κ j :=
  subst_mem_gam h hf
theorem ncSeries_subst_prodL (img : ι → NoncommPadicPowerSeries p κ) (l : List (NoncommPadicPowerSeries p ι)) :
    subst img (prodL l) = prodL (l.map (subst img)) :=
  subst_prodL img l

end NoncommPadicPowerSeries

end

end TameKummerData
