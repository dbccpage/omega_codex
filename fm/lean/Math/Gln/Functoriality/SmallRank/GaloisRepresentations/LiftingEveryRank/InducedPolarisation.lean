import Gln.Functoriality.SmallRank.GaloisRepresentations.LiftingEveryRank.InducedRepresentation
import Gln.Functoriality.SmallRank.GaloisRepresentations.AutomorphyLifting.HarrisIrreducibility
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
lemma ind_tr {g : G} (hg : g ∈ Gal L) : (gen (ind h hθ) g).val.trace =
    ∑ i, if (σ i)⁻¹ * g * σ i ∈ Gal M then ((θ ((σ i)⁻¹ * g * σ i) : Ol l) : Ql l) else 0 := by
  simp only [Matrix.trace, Matrix.diag, ind_gen h hθ hg]
lemma ind_pol_conj {e : ℕ} (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {c' : G} (hc : GreenbergWilesCohomology.Conj c') {g : G} (hg : g ∈ Gal L) :
    eps l g ^ (2 * e) * (gen (ind h hθ) (c' * g * c')).val.trace = (gen (ind h hθ) g⁻¹).val.trace := by
  have hsq := conj_sq hc
  have ci := conj_inv hc
  have cL : c' * g * c' ∈ Gal L := by
    simpa [ci] using conj_mem_gal_of_cm₃ h.fdL.1 (hu.conj_mem (K := L) hc) hg
  rw [ind_tr h hθ cL, ind_tr h hθ (inv_mem hg), Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  set y := (σ i)⁻¹ * g * σ i with hy
  set r := (σ i)⁻¹ * c' * σ i * c' with hr
  have rM : r ∈ Gal M := Gal_anti (harrisFields_inducing_le_top h) (h.real i c' hc)
  have cM : c' ∈ Gal (kp M) := hu.conj_mem hc
  have cnM : c' ∉ Gal M := h.fdM.1.cx c' hc
  have nor : ∀ z, z ∈ Gal M → c' * z * c' ∈ Gal M := fun z hz => by
    simpa [ci] using conj_mem_gal_of_cm₃ h.fdM.1 cM hz
  have e1 := grp_id (s := σ i) (g := g) hsq
  rw [← hy, ← hr] at e1
  have e2 : (σ i)⁻¹ * g⁻¹ * σ i = y⁻¹ := by rw [hy]; group
  rw [e1, e2, inv_mem_iff]
  have iff : r * (c' * (y * r) * c') ∈ Gal M ↔ y ∈ Gal M := by
    rw [mul_mem_cancel_left rM]
    refine ⟨fun z => ?_, fun z => nor _ (mul_mem z rM)⟩
    have := nor _ z
    rw [show c' * (c' * (y * r) * c') * c' = y * r by
      simp only [mul_assoc, ← mul_assoc c' c', hsq, one_mul, mul_one]] at this
    simpa using mul_mem this (inv_mem rM)
  by_cases hyM : y ∈ Gal M
  · rw [if_pos (iff.2 hyM), if_pos hyM]
    have zM := mul_mem hyM rM
    have p := polarization_condition c' cM cnM _ zM
    rw [ci] at p
    have epsr : eps l r = 1 := by
      rw [hr, eps_mul, eps_conj, ← eps_mul, hsq, eps_one]
    have epsz : eps l (y * r) = eps l g := by rw [eps_mul, epsr, mul_one, hy, eps_conj]
    rw [epsz] at p
    rw [hθ _ rM _ (nor _ zM), hθ _ hyM _ rM] at *
    have u1 : θ y⁻¹ * θ y = 1 := by rw [← hθ _ (inv_mem hyM) _ hyM, inv_mul_cancel, hom_one hθ]
    have yy : ((θ y⁻¹ : Ol l) : Ql l) * ((θ y : Ol l) : Ql l) = 1 := by
      have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) u1
      simpa using this
    have ne : ((θ y : Ol l) : Ql l) ≠ 0 := by simp
    refine mul_right_cancel₀ ne (Eq.trans ?_ yy.symm)
    simp only [Units.val_mul] at p ⊢
    push_cast at p ⊢
    linear_combination p
  · rw [if_neg (fun z => hyM (iff.1 z)), if_neg hyM, mul_zero]
lemma gen_mul {a b : G} (ha : a ∈ Gal L) (hb : b ∈ Gal L) :
    (gen (ind h hθ) (a * b)).val = (gen (ind h hθ) a).val * (gen (ind h hθ) b).val := by
  simp only [gen, ind_hom h hθ a ha b hb, map_mul, Units.val_mul]
lemma ind_pol {e : ℕ} (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1) :
    IsPolarisedOnTraces₂ (2 * e) (kp L) L (eps l) (gen (ind h hθ)) := by
  intro s hs sn g hg
  obtain ⟨c', hc⟩ := hu.conj_ex
  have ci := conj_inv hc
  have u : c' * s ∈ Gal L :=
    h.fdL.1.two c' (hu.conj_mem hc) s hs (h.fdL.1.cx c' hc) sn
  have hsq := conj_sq hc
  have e1 : c' * ((c' * s) * g * (c' * s)⁻¹) * c' = s * g * s⁻¹ := by
    have : c' * (c' * s * g * (c' * s)⁻¹) * c' = (c' * c') * (s * g * s⁻¹) * (c'⁻¹ * c') := by group
    rw [this, hsq, inv_mul_cancel, one_mul, mul_one]
  have g'L : (c' * s) * g * (c' * s)⁻¹ ∈ Gal L := mul_mem (mul_mem u hg) (inv_mem u)
  have ee : eps l ((c' * s) * g * (c' * s)⁻¹) = eps l g := by
    simpa using eps_conj (l := l) (c' * s)⁻¹ g
  rw [← e1, ← ee, ind_pol_conj h hθ polarization_condition hc g'L]
  have e2 : ((c' * s) * g * (c' * s)⁻¹)⁻¹ = (c' * s) * (g⁻¹ * (c' * s)⁻¹) := by group
  have gi : g⁻¹ * (c' * s)⁻¹ ∈ Gal L := mul_mem (inv_mem hg) (inv_mem u)
  rw [e2, gen_mul h hθ u gi, Matrix.trace_mul_comm, ← gen_mul h hθ gi u, inv_mul_cancel_right]
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
lemma ind_diag_val {x : G} (hx : x ∈ Gal Mt) (i j : Fin c) :
    (ind h hθ x).val i j = if i = j then (θ ((σ j)⁻¹ * x * σ j) : Ol l) else 0 := by
  rw [ind_diag h hθ hx]
  by_cases e : i = j
  · subst e; simp [TensorProductLifting.dg]
  · simp [TensorProductLifting.dg, e]
lemma θ_conj {u z : G} (hu : u ∈ Gal M) (hz : z ∈ Gal M) : θ (u * z * u⁻¹) = θ z := by
  rw [hθ _ (mul_mem hu hz) _ (inv_mem hu), hθ _ hu _ hz, mul_comm (θ u), mul_assoc,
    ← hθ _ hu _ (inv_mem hu), mul_inv_cancel, hom_one hθ, mul_one]
theorem ind_sep {P : Ideal Zb} (hlP : (l : Zb) ∉ P) (hw : Wild L M Mt L₂ σ θ P) :
    ∀ i j, i ≠ j → ∃ x ∈ Ine P ⊓ Gal Mt, (red (ind h hθ) x).val i i ≠ (red (ind h hθ) x).val j j := by
  obtain ⟨-, hg, p, hp, hpP, -, hpow, hsep⟩ := hw
  have hpl : p ≠ l := fun e => hlP (e ▸ hpP)
  choose gg hgg hgu using hg
  have MtM := Gal_anti (harrisFields_inducing_le_top h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  have tc : ∀ i, ∀ x ∈ Gal Mt, θ ((σ i)⁻¹ * x * σ i) = θ ((gg i)⁻¹ * x * gg i) := fun i x hx => by
    have e : (σ i)⁻¹ * x * σ i = ((σ i)⁻¹ * gg i) * ((gg i)⁻¹ * x * gg i) * ((σ i)⁻¹ * gg i)⁻¹ := by
      group
    rw [e, θ_conj h hθ (hgu i) (MtM (by simpa using norL _ (inv_mem (hgg i).2) x hx))]
  intro i j ij
  set g := (gg i)⁻¹ * gg j
  have gL : g ∈ loc L P := mul_mem (inv_mem (hgg i)) (hgg j)
  have gM : g ∉ Gal M := fun z => ij ((harrisFields_inv_mul_mem_gal_iff h i j).1 (by
    have e : (σ i)⁻¹ * σ j = ((σ i)⁻¹ * gg i) * g * ((σ j)⁻¹ * gg j)⁻¹ := by simp only [g]; group
    rw [e]; exact mul_mem (mul_mem (hgu i) z) (inv_mem (hgu j))))
  obtain ⟨y, hy, ne⟩ := hsep g gL gM
  set x := gg j * y * (gg j)⁻¹
  have hx : x ∈ Ine P ⊓ Gal Mt := ⟨conj_mem_inertia_of_mem_decomposition₆ (hgg j).1 hy.1, norL _ (hgg j).2 _ hy.2⟩
  refine ⟨x, hx, fun e => ne ?_⟩
  rw [red_val, red_val, ind_diag_val h hθ hx.2, ind_diag_val h hθ hx.2, if_pos rfl, if_pos rfl,
    tc i x hx.2, tc j x hx.2] at e
  have e1 : (gg i)⁻¹ * x * gg i = g * y * g⁻¹ := by simp only [x, g]; group
  have e2 : (gg j)⁻¹ * x * gg j = y := by simp only [x]; group
  rw [e1, e2] at e
  have gy : g * y * g⁻¹ ∈ Ine P ⊓ Gal Mt := ⟨conj_mem_inertia_of_mem_decomposition₆ gL.1 hy.1, norL _ gL.2 _ hy.2⟩
  exact red_root hp hpl (hpow _ gy) (hpow _ hy) e
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
def residualInducedHom : Gal L →* GL (Fin c) (kl l) :=
  MonoidHom.mk' (fun g => red (ind h hθ) g) fun a b => (ind_hom h hθ).red _ a.2 _ b.2
lemma residualInducedHom_range : ((residualInducedHom h hθ).range : Set (GL (Fin c) (kl l))) = red (ind h hθ) '' Gal L := by
  ext x; simp [residualInducedHom]
omit hθ in
lemma pow_mem (hMt : Mt = M) {g : G} (hg : g ∈ Gal L) : g ^ c ∈ Gal M := by
  subst hMt
  let N := (Gal Mt).subgroupOf (Gal L)
  have : N.Normal := ⟨fun n hn a => by
    show ((a * n * a⁻¹ : Gal L) : G) ∈ Gal Mt
    exact h.nor a (Gal_anti (inf_le_left : kp L ≤ L) a.2) n hn⟩
  let f : Fin c → Gal L ⧸ N := fun j => ((⟨σ j, harrisFields_rep_mem_gal h j⟩ : Gal L) : Gal L ⧸ N)
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => ?_, fun q => ?_⟩
    · have := QuotientGroup.eq.1 e
      exact (harrisFields_inv_mul_mem_gal_iff h i j).1 this
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h.rep x hx
      exact ⟨j, QuotientGroup.eq.2 hj⟩
  have : Finite (Gal L ⧸ N) := Finite.of_surjective f bij.2
  have card : Nat.card (Gal L ⧸ N) = c := by rw [← Nat.card_eq_of_bijective f bij, Nat.card_eq_fintype_card, Fintype.card_fin]
  have := pow_card_eq_one' (G := Gal L ⧸ N) (x := ((⟨g, hg⟩ : Gal L) : Gal L ⧸ N))
  rw [card, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at this
  exact this
lemma finite_range_residualInducedHom (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) :
    Finite (residualInducedHom h hθ).range := by
  have := TensorProductLifting.fin_img h.fdL.1.fd (ind_rep h hθ cθ)
  rw [← residualInducedHom_range h hθ] at this
  exact this.to_subtype
lemma not_dvd_card_range_residualInducedHom (cθ : ContinuousOn (fun g => ((θ g : Ol l) : Ql l)) (Gal M)) (hMt : Mt = M)
    (hc : ¬ l ∣ c) : ¬ l ∣ Nat.card (residualInducedHom h hθ).range := by
  have := finite_range_residualInducedHom h hθ cθ
  intro dv
  obtain ⟨⟨A, hA⟩, hx⟩ := exists_prime_orderOf_dvd_card' (G := (residualInducedHom h hθ).range) l dv
  have oA : orderOf A = l := (Subgroup.orderOf_coe _).trans hx
  obtain ⟨⟨g, hg⟩, hgA⟩ := MonoidHom.mem_range.1 hA
  have gc := pow_mem h hMt hg
  have e : A ^ c = red (ind h hθ) (g ^ c) := by
    rw [← hgA, ← map_pow]; rfl
  have diag : (red (ind h hθ) (g ^ c)).val = Matrix.diagonal fun j =>
      IsLocalRing.residue (Ol l) (θ ((σ j)⁻¹ * g ^ c * σ j) : Ol l) := by
    ext i j
    rw [red_val, ind_diag_val h hθ (hMt ▸ gc)]
    by_cases ij : i = j
    · subst ij; simp
    · simp [ij]
  have Al : A ^ l = 1 := by have := pow_orderOf_eq_one A; rwa [oA] at this
  have one : (A ^ c) ^ l = 1 := by rw [← pow_mul, mul_comm, pow_mul, Al, one_pow]
  have one' : A ^ c = 1 := by
    refine Units.ext ?_
    rw [e, diag, Units.val_one]
    refine pow_l_diag ?_
    rw [← diag, ← e, ← Units.val_pow_eq_pow_val, one, Units.val_one]
  have := orderOf_dvd_of_pow_eq_one one'
  rw [oA] at this
  exact hc this
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
variable (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ)
include h hθ
lemma red_diag {x : G} (hx : x ∈ Gal Mt) : (red (ind h hθ) x).val = Matrix.diagonal fun j =>
    IsLocalRing.residue (Ol l) (θ ((σ j)⁻¹ * x * σ j) : Ol l) := by
  ext i j
  rw [red_val, ind_diag_val h hθ hx]
  by_cases ij : i = j
  · subst ij; simp
  · simp [ij]
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
lemma red_one (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {x : G} (hx : x ∈ Gal Mt)
    (o : ∀ j, ru l (θ ((σ j)⁻¹ * x * σ j)) = 1) : red (ind h hθ) x = 1 := Units.ext (by
  rw [red_diag h hθ hx, Units.val_one, ← Matrix.diagonal_one]
  exact congrArg _ (funext fun j => congrArg Units.val (o j)))
lemma red_eq (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ θ' : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) (hθ' : IsHom (Gal M) θ')
    (q : ∀ g, ru l (θ g) = ru l (θ' g)) {g : G} (hg : g ∈ Gal L) : red (ind h hθ) g = red (ind h hθ') g :=
  Units.ext (by
    ext i j
    rw [red_val, red_val, ind_val h hθ hg, ind_val h hθ' hg]
    simp only [indA, Matrix.of_apply]
    split_ifs
    · exact congrArg Units.val (q _)
    · rfl)
end
end AutomorphyLifting.E.HarrisInducedRep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf
section
variable {l : ℕ} [Fact l.Prime]
def wt {c : ℕ} (Φ : Set (Ideal Zb)) (e : ℕ) (w : Fin c → ℤ) (τ : Qb →+* Ql l) : Multiset ℤ :=
  Finset.univ.val.map fun j => sw Φ τ (w j) (2 * e - w j)

lemma sw_eq_left_of_mem {Φ : Set (Ideal Zb)} {τ : Qb →+* Ql l} {P : Ideal Zb} (h : PadicHodge.Ind τ P) (m : P ∈ Φ) (x y : ℤ) :
    sw Φ τ x y = x := if_pos ⟨P, m, h⟩

lemma sw_eq_right_of_not_mem {Φ : Set (Ideal Zb)} {τ : Qb →+* Ql l} {P : Ideal Zb} (h : PadicHodge.Ind τ P) (m : P ∉ Φ) (x y : ℤ) :
    sw Φ τ x y = y := if_neg fun ⟨P', m', h'⟩ => m (by
  rwa [show P = P' from Ideal.ext fun x => (h x).trans (h' x).symm])
end
section
variable {l : ℕ} [Fact l.Prime]
variable {c e : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G} {θ : G → (Ol l)ˣ}
lemma pol_conj (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hr : IsRep (Gal M) (c1 θ))
    (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {c' : G} (hc : GreenbergWilesCohomology.Conj c') (j : Fin c) {g : G} (hg : g ∈ Gal Mt) :
    θ ((σ j)⁻¹ * g * σ j) = PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g * (θ ((σ j)⁻¹ * (c' * g * c') * σ j))⁻¹ := by
  have hθ := c1_hom hr
  have hsq := conj_sq hc
  have ci := conj_inv hc
  set Y := (σ j)⁻¹ * g * σ j
  set r := (σ j)⁻¹ * c' * σ j * c'
  have rM : r ∈ Gal M := Gal_anti (harrisFields_inducing_le_top h) (h.real j c' hc)
  have YM : Y ∈ Gal M := Gal_anti (harrisFields_inducing_le_top h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) g hg)
  have e1 : (σ j)⁻¹ * (c' * g * c') * σ j = r * (c' * Y * c') * r⁻¹ := by
    have := (show (σ j)⁻¹ * (c' * g * c'⁻¹) * σ j = r * (c'⁻¹ * Y * c') * r⁻¹ by simp only [r, Y]; group)
    rwa [ci] at this
  have p := polarization_condition c' (hu.conj_mem hc) (h.fdM.1.cx c' hc) Y YM
  rw [ci] at p
  have cYM : c' * Y * c' ∈ Gal M := by simpa [ci] using conj_mem_gal_of_cm₃ h.fdM.1 (hu.conj_mem hc) YM
  rw [e1, θ_conj h hθ rM cYM]
  have ey : eps l Y = eps l g := eps_conj _ _
  rw [ey] at p
  refine units_eq ?_
  have ne : ((θ (c' * Y * c') : Ol l) : Ql l) ≠ 0 := by simp
  have ne2 : eps l g ≠ 0 := PolarisedDeformation.hu.eps_ne g
  have ui : (((θ (c' * Y * c'))⁻¹ : (Ol l)ˣ) : Ol l) = (((θ (c' * Y * c') : Ol l) : Ql l))⁻¹ := by
    refine eq_inv_of_mul_eq_one_left ?_
    have key : ((θ (c' * Y * c'))⁻¹ : (Ol l)ˣ) * θ (c' * Y * c') = 1 := inv_mul_cancel _
    have := congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) key
    simpa only [Units.val_mul, Units.val_one, MulMemClass.coe_mul, OneMemClass.coe_one] using this
  have h1 : ((PolarisedDeformation.hu.te l (-(2 * e : ℕ)) g : Ol l) : Ql l) = (eps l g ^ (2 * e))⁻¹ := by
    rw [PolarisedDeformation.hu.cyclotomicPower_val, zpow_neg, zpow_natCast]
  simp only [Units.val_mul, MulMemClass.coe_mul, h1, ui]
  field_simp
  linear_combination p
theorem alpha_deRham {K : Fld} (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hK : Fd K) (hKL : K ≤ L) (hr : IsRep (Gal M) (c1 θ))
    (polarization_condition : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Fin c → ℤ} (hT : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P))
    (hψ : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ})
    (hv : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = Finset.univ.val.map w)
    {Φ : Set (Ideal Zb)} (hΦ : IsPlaceCMType l K Φ) (tΦ : ∀ t ∈ T, t ∈ Φ)
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (lT : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
      θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s))
    {P : Ideal Zb} (hP : P.IsMaximal) (hl : (l : Zb) ∈ P) :
    ∃ a : Fin c → (Qb →+* Ql l) → ℤ, (∀ j, PadicHodge.cris 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) fun τ => {a j τ}) ∧
      ∀ τ, PadicHodge.Ind τ P → (Finset.univ.val.map fun j => a j τ) = wt Φ e w τ := by
  have fL : FiniteDimensional ℚ L := h.fdL.1.fd
  have hθ := c1_hom hr
  have nP := (hT P hP).1 hl
  simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at nP
  obtain ⟨t, ht, x, hx, rfl⟩ := nP
  have GMt : ∀ g ∈ loc L (x • t), g ∈ Gal Mt := fun g hg => hell _ hP hl hg
  have rα : ∀ j, IsRep (loc L (x • t)) (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) := fun j =>
    c1_conj_rep hr fun g hg => Gal_anti (harrisFields_inducing_le_top h) (by
      simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) g (GMt g hg))
  by_cases hxK : x ∈ Gal K
  · obtain ⟨π, hπ⟩ := lT t ht x hxK
    refine ⟨fun j τ => v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_conjugate_character_on_inertia hKL hxK hP hl
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (hπ j), fun τ hτ => ?_⟩
    rw [map_perm π (fun j => v t j (τ.comp (x : Qb →+* Qb)))]
    simp only [wt, sw_eq_left_of_mem hτ (hΦ.inv t (tΦ t ht) x hxK)]
    exact hv t ht _ hτ.smul
  · obtain ⟨c', hc⟩ := hu.conj_ex
    have hsq := conj_sq hc
    have ci := conj_inv hc
    have x'K : c' * x ∈ Gal K := hK.1.two c' (hu.conj_mem hc) x hx (hK.1.cx c' hc) hxK
    obtain ⟨π, hπ⟩ := lT t ht (c' * x) x'K
    refine ⟨fun j τ => 2 * (e : ℤ) - v t (π j) (τ.comp (x : Qb →+* Qb)), fun j => exists_character_at_conjugate_place hK.1 hKL hx hP hl e
      (hψ t ht (π j)).1 (hψ t ht (π j)).2.1 (hψ t ht (π j)).2.2 (rα j) (fun g hg => ?_), fun τ hτ => ?_⟩
    · have gMt : g ∈ Gal Mt := GMt g ⟨Ideal.inertia_le_stabilizer _ hg.1, hg.2⟩
      rw [pol_conj h hr polarization_condition hc j gMt]
      have m1 : c' * g * c' ∈ Ine ((c' * x) • t) ⊓ Gal L := by
        refine ⟨?_, ?_⟩
        · rw [mul_smul]; simpa [ci] using conj_mem_inertia_smul₁₀ (g := c') hg.1
        · simpa [ci] using conj_mem_gal_of_cm₃ h.fdL.1 (hu.conj_mem hc) hg.2
      rw [hπ j _ m1]
      congr 2
      have e2 : (c' * x)⁻¹ * (c' * g * c') * (c' * x) = x⁻¹ * (c'⁻¹ * c') * g * (c' * c') * x := by group
      rw [e2, hsq, inv_mul_cancel, mul_one, mul_one]
    · rw [map_perm π (fun j => 2 * (e : ℤ) - v t j (τ.comp (x : Qb →+* Qb)))]
      have := congrArg (Multiset.map fun a => 2 * (e : ℤ) - a) (hv t ht _ hτ.smul)
      rw [Multiset.map_map, Multiset.map_map] at this
      simp only [wt, sw_eq_right_of_not_mem hτ ((hΦ.cj t (hΦ.max t (tΦ t ht)).1 (hΦ.max t (tΦ t ht)).2 x hx hxK).1 (tΦ t ht))]
      exact this
theorem wt_ex (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hr : IsRep (Gal M) (c1 θ)) {w : (Qb →+* Ql l) → Multiset ℤ}
    (hell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (ha : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → ∃ a : Fin c → (Qb →+* Ql l) → ℤ,
      (∀ j, PadicHodge.cris 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) ∧
      PadicHodge.deRhamWithHodgeTateWeights 1 l L P (c1 fun g => θ ((σ j)⁻¹ * g * σ j)) fun τ => {a j τ}) ∧
      ∀ τ, PadicHodge.Ind τ P → (Finset.univ.val.map fun j => a j τ) = w τ) :
    ∃ u : (Qb →+* Ql l) → ℤ, (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.cris 1 l M P (c1 θ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l M P (c1 θ) fun τ => {u τ}) ∧
      ∀ τ : Qb →+* Ql l, (Finset.univ.val.map fun j => u (τ.comp (σ j : Qb →+* Qb))) = w τ := by
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have hL := PadicHodge.local_admissibility_laws l
  have hθ := c1_hom hr
  choose! a ha1 ha2 using ha
  choose Pt hPt using PadicHodge.exists_P (p := l)
  have uq : ∀ τ P, PadicHodge.Ind τ P → Pt τ = P := fun τ P hP => Ideal.ext fun x => (hPt τ x).trans (hP x).symm
  obtain ⟨j₀, hj, -⟩ := h.rep 1 (one_mem _)
  rw [mul_one] at hj
  have main : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P →
      PadicHodge.cris 1 l M P (c1 θ) ∧ PadicHodge.deRhamWithHodgeTateWeights 1 l M P (c1 θ) fun τ => {a (Pt τ) j₀ τ} := fun P hP hl => by
    have iso : Iso (loc M P) (gen (c1 fun g => θ ((σ j₀)⁻¹ * g * σ j₀))) (gen (c1 θ)) := ⟨1, fun g hg => by
      have := θ_conj h hθ hj hg.2
      rw [inv_inv] at this
      simp only [one_mul, inv_one, mul_one, gen, TensorProductLifting.dg, this]⟩
    exact ⟨PadicHodge.cris_res hL fM (hu.loc_anti h.le P) iso (ha1 P hP hl j₀).1,
      deRham_congr_weights₂ (PadicHodge.deRham_restrict_iso hL fM (hu.loc_anti h.le P) iso (ha1 P hP hl j₀).2) fun τ hτ => by rw [uq τ P hτ]⟩
  refine ⟨fun τ => a (Pt τ) j₀ τ, main, fun τ => ?_⟩
  have hP := (hPt τ).max
  have hl : (l : Zb) ∈ Pt τ := (hPt τ _).2 (by simpa using LocalLiftingRing.norm_natCast_lt_one_and_ne_zero.1)
  rw [← ha2 _ hP hl τ (hPt τ)]
  refine Multiset.map_congr rfl fun j _ => ?_
  have m' : ((σ j)⁻¹ • Pt τ).IsMaximal := WeilDeligneTheory.A.max_smul hP _
  have l' : (l : Zb) ∈ (σ j)⁻¹ • Pt τ := Same.nat (k := L) ⟨_, inv_mem (harrisFields_rep_mem_gal h j), rfl⟩ hl
  have mv := (PadicHodge.move hL (k := M) (k' := L) (P := (σ j)⁻¹ • Pt τ) (s := σ j)
    (by rw [smul_inv_smul]; exact at_of hP hl) (fun g hg => by
      rw [smul_inv_smul] at hg
      refine Subgroup.mem_inf.2 ⟨?_, Gal_anti (harrisFields_inducing_le_top h) (by
        simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) g (hell _ hP hl hg))⟩
      show ((σ j)⁻¹ * g * σ j) • (σ j)⁻¹ • Pt τ = _
      have : g • Pt τ = Pt τ := (Subgroup.mem_inf.1 hg).1
      rw [mul_smul, mul_smul, smul_inv_smul, this]) (c1 θ)).2 _ (main _ m' l').2
  rw [smul_inv_smul] at mv
  exact Multiset.singleton_inj.1 ((mv.2 τ (hPt τ)).2.uniq ((ha1 _ hP hl j).2.2 τ (hPt τ)).2)
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ}
structure CMTypeDataAtEll (e : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin c → G → (Ol l)ˣ)
    (v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ) (w : Fin c → ℤ) (Φ : Set (Ideal Zb)) : Prop where
  fd : Fd K
  cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P)
  ch : ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ t j)) ∧
    PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ t j)) fun τ => {v t j τ}
  wt : ∀ t ∈ T, ∀ τ, PadicHodge.Ind τ t → (Finset.univ.val.map fun j => v t j τ) = Finset.univ.val.map w
  cmt : IsPlaceCMType l K Φ
  sub : ∀ t ∈ T, t ∈ Φ
structure Dat (e : ℕ) (K : Fld) (T : Finset (Ideal Zb)) (ψ : Ideal Zb → Fin c → G → (Ol l)ˣ)
    (D : Set (Ideal Zb)) (L M Mt L₂ : Fld) (σ : Fin c → G) (θ : G → (Ol l)ˣ) : Prop where
  har : HarrisFieldsEveryRank c L M Mt L₂ σ
  le : K ≤ L
  ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt
  out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt
  rep : IsRep (Gal M) (c1 θ)
  pol : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
    eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1
  wild : ∀ P ∈ D, Wild L M Mt L₂ σ θ P
  lT : ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
    θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s)
variable {e : ℕ} {K L M Mt L₂ : Fld} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ}
  {v : Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ} {w : Fin c → ℤ} {D Φ : Set (Ideal Zb)} {σ : Fin c → G}
  {θ : G → (Ol l)ˣ}
theorem chi_ex [NumberField M] (I : CMTypeDataAtEll e K T ψ v w Φ) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    ∃ χ : Cusp M (Fin 1), IsUnitaryConjSelfDual χ ∧ PolarisedDeformation.IsAttachedIntegerExponent χ ι e (c1 θ) ∧
    (∃ b : (Qb →+* ℂ) → ℂ, ∀ φ, χ.inf (rsC M φ) = {b φ} ∧
      (Finset.univ.val.map fun j => b (φ.comp (σ j : Qb →+* Qb))) =
        characterInfinityType ι Φ e w φ) ∧
    ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∉ P → IsUnlinkedPrincipalSeries χ P {fun g => ι ((θ g : Ol l) : Ql l)}) ∧
      ((l : Zb) ∈ P → Sph χ P) := by
  obtain ⟨u, hu1, hu2⟩ := wt_ex d.har d.rep d.ell fun P hP hl =>
    alpha_deRham d.har I.fd d.le d.rep d.pol I.cov I.ch I.wt I.cmt I.sub d.ell d.lT hP hl
  obtain ⟨χ, a1, a2, a3, a4, -⟩ := PolarisedDeformation.K.ch l M ι e θ u d.har.fdM d.rep (fun s hs sn g hg => by
    have := d.pol s hs sn g hg
    rwa [← zpow_natCast, Nat.cast_mul, Nat.cast_ofNat] at this) fun P hP hl => (hu1 P hP hl).2
  refine ⟨χ, a1, a2, ⟨fun φ => ((e - u (ι.symm.toRingHom.comp φ) : ℤ) : ℂ), fun φ => ⟨?_, ?_⟩⟩,
    fun P hP => ⟨(a4 P hP).1, fun hl => ((a4 P hP).2 hl).2 (hu1 P hP hl).1⟩⟩
  · have := a3 (ι.symm.toRingHom.comp φ)
    rwa [show ι.toRingHom.comp (ι.symm.toRingHom.comp φ) = φ from RingHom.ext fun x => by simp] at this
  · have := congrArg (Multiset.map fun a : ℤ => ((e - a : ℤ) : ℂ)) (hu2 (ι.symm.toRingHom.comp φ))
    rw [wt, Multiset.map_map, Multiset.map_map] at this
    exact this
theorem ram_ex (hLo : PolarisedDeformation.K.Lo) (I : CMTypeDataAtEll e K T ψ v w Φ) (d : Dat e K T ψ D L M Mt L₂ σ θ) (ι : Ql l ≃+* ℂ) :
    (∃ B : Finset ℕ, ∀ P : Ideal Zb, P.IsMaximal → Off B P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) ∧
    ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∃ N : Fld, FiniteDimensional ℚ N ∧ IsGaloisOverRat₂ N ∧
      ∀ g ∈ Ine P ⊓ Gal M, g ∈ Gal N → θ g = 1 := by
  have := hu.nf d.har.fdM
  obtain ⟨χ, a1, ⟨-, B, hB⟩, -, a4⟩ := chi_ex I d ι
  refine ⟨⟨B, fun P hP o g hg => c1_one.1 ((hB P hP o).2.1 g hg)⟩, fun P hP hl => ?_⟩
  obtain ⟨N, fN, gN, hN⟩ := ((hLo 1 M χ P one_pos d.har.fdM a1.1).2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.2
  refine ⟨N, fN, fun g h hh => gN.2 g (Gal_bot g) h hh, fun g hg gn => units_eq (ι.injective ?_)⟩
  simpa using hN _ (Multiset.mem_singleton_self _) g ⟨hg, gn⟩
lemma conj_mem_inertia_inf_gal₂ (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (j : Fin c) {P : Ideal Zb} {g : G} (hg : g ∈ Ine P) (hm : g ∈ Gal Mt) :
    (σ j)⁻¹ * g * σ j ∈ Ine ((σ j)⁻¹ • P) ⊓ Gal M :=
  Subgroup.mem_inf.2 ⟨by simpa using conj_mem_inertia_smul₁₀ (g := (σ j)⁻¹) hg, Gal_anti (harrisFields_inducing_le_top h) (by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j))) g hm)⟩
theorem fil_of [NumberField M] (hLo : PolarisedDeformation.K.Lo) (I : CMTypeDataAtEll e K T ψ v w Φ) (d : Dat e K T ψ D L M Mt L₂ σ θ)
    (hD : IsSplitPlaceSetAwayFromEll l K D) (ι : Ql l ≃+* ℂ)
    (unr : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal M, θ g = 1) :
    ∃ χ, Fil L M Mt L₂ σ ι e Φ w D θ (ind d.har (c1_hom d.rep)) χ := by
  have h := d.har
  have hθ := c1_hom d.rep
  have fL := h.fdL.1.fd
  obtain ⟨χ, a1, a2, a3, a4⟩ := chi_ex I d ι
  have rW := ind_rep h hθ (c1_cont d.rep)
  refine ⟨χ, a1, a2, ind_isInd h hθ, rW, ind_pol h hθ d.pol, fun s hs sn g hg => ?_, a3,
    fun P hP => (a4 P hP).1, fun P hP nD => ⟨?_, d.out P hP nD, fun hl g hg => ?_⟩, d.wild,
    fun P hP hl => ⟨d.ell P hP hl, ?_⟩⟩
  · have p := d.pol s hs sn g hg
    have u1 : θ g⁻¹ * θ g = 1 := by rw [← hθ _ (inv_mem hg) _ hg, inv_mul_cancel, hom_one hθ]
    have yy : ((θ g⁻¹ : Ol l) : Ql l) * ((θ g : Ol l) : Ql l) = 1 := by
      simpa using congrArg (fun u : (Ol l)ˣ => ((u : Ol l) : Ql l)) u1
    simp only [Matrix.trace_fin_one, c1_gen]
    linear_combination ((θ g⁻¹ : Ol l) : Ql l) * p -
      eps l g ^ (2 * e) * ((θ (s * g * s⁻¹) : Ol l) : Ql l) * yy
  · by_cases hl : (l : Zb) ∈ P
    · exact (a4 P hP).2 hl
    · have lo := hLo 1 M χ P one_pos h.fdM a1.1
      refine lo.2.2.2.1.2 ((lo.2.2.2.2.2.2.2.1 _ ((a4 P hP).1 hl)).2.2.1 _ ?_)
      rw [Multiset.replicate_one]
      exact Multiset.Rel.cons (fun g hg => by simp [unr P hP nD hl g hg]) Multiset.Rel.zero
  · have gM := d.out P hP nD hg
    rw [ind_diag h hθ gM]
    have one : ∀ j, θ ((σ j)⁻¹ * g * σ j) = 1 := fun j =>
      unr _ (WeilDeligneTheory.A.max_smul hP _) (fun z => nD (by
        simpa using hD.inv _ z (σ j) (Gal_anti (inf_le_left.trans d.le) (harrisFields_rep_mem_gal h j))))
        (fun z => hl (Same.nat (k := L) ⟨σ j, harrisFields_rep_mem_gal h j, by simp⟩ z)) _ (conj_mem_inertia_inf_gal₂ h j hg.1 gM)
    exact Units.ext (by simp [TensorProductLifting.dg, one])
  · obtain ⟨a, b1, b2⟩ := alpha_deRham h I.fd d.le d.rep d.pol I.cov I.ch I.wt I.cmt I.sub d.ell d.lT hP hl
    have eq : ∀ g ∈ loc L P, ind h hθ g = TensorProductLifting.dg (fun j x => θ ((σ j)⁻¹ * x * σ j)) g :=
      fun g hg => ind_diag h hθ (d.ell P hP hl hg)
    have cl := kf.deRham_diagonal_characters (at_of hP hl : LocalLiftingRing.At l L P) (fun j x => θ ((σ j)⁻¹ * x * σ j))
      (TensorProductLifting.isRep_diagonalCharacters_iff.2 fun j => isCharacter_of_isRep₂ (b1 j).1.1.2.2.2)
    have iso : Iso (loc L P) (gen (TensorProductLifting.dg fun j x => θ ((σ j)⁻¹ * x * σ j))) (gen (ind h hθ)) :=
      ⟨1, fun g hg => by simp only [one_mul, inv_one, mul_one, gen, eq g hg]⟩
    exact ⟨PadicHodge.cris_res (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.1.2 fun j => (b1 j).1),
      deRham_congr_weights₂ (PadicHodge.deRham_restrict_iso (PadicHodge.local_admissibility_laws l) fL le_rfl iso (cl.2 a fun j => (b1 j).2)) b2⟩
end
end AutomorphyLifting.E.HarrisInducedRep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {L M Mt L₂ : Fld} {σ : Fin c → G}
lemma relIndex_loc_eq_of_ns (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {P : Ideal Zb} (n : IsNonsplitIn L M L₂ σ P) :
    (loc M P).relIndex (loc L P) = c := by
  choose gg hgg hgu using n.2
  let f : Fin c → loc L P ⧸ (loc M P).subgroupOf (loc L P) := fun j => QuotientGroup.mk ⟨gg j, hgg j⟩
  have bij : Function.Bijective f := by
    refine ⟨fun i j e => (harrisFields_inv_mul_mem_gal_iff h i j).1 ?_, fun q => ?_⟩
    · have z : (gg i)⁻¹ * gg j ∈ Gal M := by
        have := QuotientGroup.eq.1 e
        exact (show (gg i)⁻¹ * gg j ∈ loc M P from this).2
      have e : (σ i)⁻¹ * σ j = ((σ i)⁻¹ * gg i) * ((gg i)⁻¹ * gg j) * ((σ j)⁻¹ * gg j)⁻¹ := by group
      rw [e]; exact mul_mem (mul_mem (hgu i) z) (inv_mem (hgu j))
    · obtain ⟨⟨x, hx⟩, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨j, hj, -⟩ := h.rep x hx.2
      refine ⟨j, QuotientGroup.eq.2 ?_⟩
      show (gg j)⁻¹ * x ∈ loc M P
      refine Subgroup.mem_inf.2 ⟨(Subgroup.mem_inf.1 (mul_mem (inv_mem (hgg j)) hx)).1, ?_⟩
      simpa [mul_assoc] using mul_mem (inv_mem (hgu j)) hj
  rw [Subgroup.relIndex, Subgroup.index, ← Nat.card_eq_of_bijective f bij]; simp
lemma mem_gal_of_mem_inertia_of_ns (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {P : Ideal Zb} (n : IsNonsplitIn L M L₂ σ P) {x : G} (hx : x ∈ Ine P ⊓ Gal M) :
    x ∈ Gal Mt := by
  rw [h.cap]; exact Subgroup.mem_inf.2 ⟨hx.2, n.1 (mem_local_of_mem_inertia₂ hx.1 (Gal_anti h.le hx.2))⟩
lemma exists_isRep_wc (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {u : Ideal Zb} (hu : u.IsMaximal) (n : IsNonsplitIn L M L₂ σ u)
    (hp : ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ u ∧ p.Coprime c) :
    ∃ φ : G → (Ol l)ˣ, IsRep (loc M u) (c1 φ) ∧ IsWildWithDistinctConjugates L M c u φ := by
  obtain ⟨p, p1, p2, p3⟩ := hp
  obtain ⟨φ, a, b, d⟩ := locWild l L M u p h.fdM.1.fd h.le hu p1 p2
    (fun g hg x hx => Gal_anti (harrisFields_inducing_le_top h) (h.comm g (n.1 hg) x (n.1 hx))) (by rwa [relIndex_loc_eq_of_ns h n])
  exact ⟨φ, a, p, p1, p2, p3, b, d⟩
lemma wild_of (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ φ : G → (Ol l)ˣ} {e : ℕ} (hθ : IsHom (Gal M) θ)
    (hp : ∀ s ∈ Gal (kp M), s ∉ Gal M → ∀ g ∈ Gal M,
      eps l g ^ (2 * e) * (((θ g : Ol l) : Ql l) * ((θ (s * g * s⁻¹) : Ol l) : Ql l)) = 1)
    {u : Ideal Zb} (hm : u.IsMaximal) (hl : (l : Zb) ∉ u) {g : G} (hg : g ∈ Gal (kp M))
    (n : IsNonsplitIn L M L₂ σ u) (n' : IsNonsplitIn L M L₂ σ (g • u)) (w : IsWildWithDistinctConjugates L M c u φ)
    (eq : ∀ x ∈ Ine u ⊓ Gal M, θ x = φ x) : Wild L M Mt L₂ σ θ (g • u) := by
  obtain ⟨p, p1, p2, p3, w1, w2⟩ := w
  refine ⟨n'.1, n'.2, p, p1, Same.nat ⟨g, hg, rfl⟩ p2, p3, fun y hy => ?_, fun y hy yn => ?_⟩
  · have m : g⁻¹ * y * g ∈ Ine u ⊓ Gal M :=
      ⟨inv_conj_mem_inertia_of_smul hy.1, inv_conj_mem_gal_of_fd h.fdM hg (Gal_anti (harrisFields_inducing_le_top h) hy.2)⟩
    have := sign_ex hθ hp hm hl hg m
    rw [show g * (g⁻¹ * y * g) * g⁻¹ = y by group, eq _ m] at this
    rw [this]; split_ifs <;> simp [w1 _ m]
  · have gL : g ∈ Gal (kp L) := Gal_anti (hu.totally_real_subfield_mono h.le) hg
    have y1 : g⁻¹ * y * g ∈ loc L u := Subgroup.mem_inf.2 ⟨dec_conj hy.1, inv_conj_mem_gal_of_fd h.fdL gL hy.2⟩
    obtain ⟨x, hx, ne⟩ := w2 _ y1 fun z => yn (by simpa [mul_assoc] using conj_mem_gal_of_cm₃ h.fdM.1 hg z)
    have m1 : g * x * g⁻¹ ∈ Ine (g • u) ⊓ Gal M := ⟨conj_mem_inertia_smul₁₀ hx.1, conj_mem_gal_of_cm₃ h.fdM.1 hg hx.2⟩
    have m2 : (g⁻¹ * y * g) * x * (g⁻¹ * y * g)⁻¹ ∈ Ine u ⊓ Gal M := ⟨conj_mem_inertia_of_mem_decomposition₆ y1.1 hx.1,
      Gal_anti (harrisFields_inducing_le_top h) (h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) y1.2) _ (mem_gal_of_mem_inertia_of_ns h n hx))⟩
    refine ⟨g * x * g⁻¹, ⟨m1.1, mem_gal_of_mem_inertia_of_ns h n' m1⟩, fun z => ne ?_⟩
    rw [show y * (g * x * g⁻¹) * y⁻¹ = g * ((g⁻¹ * y * g) * x * (g⁻¹ * y * g)⁻¹) * g⁻¹ by group,
      sign_ex hθ hp hm hl hg m2, sign_ex hθ hp hm hl hg hx, eq _ m2, eq _ hx] at z
    split_ifs at z
    · exact z
    · exact inv_injective z
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
variable {T TL : Finset (Ideal Zb)} {tt : Ideal Zb → Ideal Zb} {xx : Ideal Zb → G}
lemma placeRepresentatives_inj (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hK : Fd K) (le : K ≤ L)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (hT : ∀ t ∈ T, (l : Zb) ∈ t ∧ Spl K t)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    {R R' : Ideal Zb} (hR : R ∈ TL) (hR' : R' ∈ TL) {j j' : Fin c}
    (s : Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (((σ j')⁻¹ * xx R') • tt R')) : R = R' ∧ j = j' := by
  obtain ⟨g, hg, e⟩ := s
  obtain ⟨a1, a2, a3⟩ := r.mem R hR
  obtain ⟨b1, b2, b3⟩ := r.mem R' hR'
  have KK : Gal K ≤ Gal (kp K) := Gal_anti inf_le_left
  have σK : ∀ j, σ j ∈ Gal K := fun j => Gal_anti le (harrisFields_rep_mem_gal h j)
  have y1 := mul_mem (inv_mem (σK j)) a2
  have y2 := mul_mem (inv_mem (σK j')) b2
  have gK : g ∈ Gal (kp K) := Gal_anti (hu.totally_real_subfield_mono (le.trans h.le)) hg
  have m := mul_mem (mul_mem (inv_mem (KK y2)) gK) (KK y1)
  have e1 : tt R' = (((σ j')⁻¹ * xx R')⁻¹ * g * ((σ j)⁻¹ * xx R)) • tt R := by
    rw [mul_smul, mul_smul, ← e, inv_smul_smul]
  have et := rT.2 _ a1 _ b1 ⟨_, m, e1⟩
  have z := (hT _ a1).2 (Subgroup.mem_inf.2 ⟨(e1.symm.trans et.symm : _ • tt R = tt R), m⟩)
  rw [mul_mem_cancel_right y1, mul_mem_cancel_left (inv_mem y2)] at z
  have gM : g ∈ Gal M := hu.cm_key hK h.fdM (le.trans h.le) ⟨hg, z⟩
  rw [mul_smul, mul_smul, ← a3, ← b3] at e
  have mL := mul_mem (mul_mem (harrisFields_rep_mem_gal h j') (Gal_anti h.le gM)) (inv_mem (harrisFields_rep_mem_gal h j))
  have e2 : R' = (σ j' * g * (σ j)⁻¹) • R := by rw [mul_smul, mul_smul, ← e, smul_inv_smul]
  have eR := r.reps.2 _ hR _ hR' ⟨_, mL, e2⟩
  refine ⟨eR, (harrisFields_inv_mul_mem_gal_iff h j j').1 ?_⟩
  have n := ell R (r.reps.1 R hR) (by rw [a3]; exact Same.nat ⟨_, a2, rfl⟩ (hT _ a1).1)
    (Subgroup.mem_inf.2 ⟨(e2.symm.trans eR.symm : _ • R = R), mL⟩)
  have n2 := Gal_anti (harrisFields_inducing_le_top h) (h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem (harrisFields_rep_mem_gal h j'))) _ n)
  simpa [mul_assoc] using mul_mem (inv_mem gM) n2
lemma placeRepresentatives_cov (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hK : Fd K)
    {t : Ideal Zb} (ht : t ∈ T) {x : G} (hx : x ∈ Gal (kp K)) :
    ∃ R ∈ TL, ∃ j, Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (x • t) := by
  have key : ∀ s ∈ Gal K, ∃ R ∈ TL, ∃ j, Same (kp M) (((σ j)⁻¹ * xx R) • tt R) (s • t) := fun s hs => by
    obtain ⟨R, hR, y, hy, e⟩ := r.cov t ht s hs
    obtain ⟨j, hj, -⟩ := h.rep y⁻¹ (inv_mem hy)
    refine ⟨R, hR, j, y * σ j, Gal_anti inf_le_left (by simpa using inv_mem hj), ?_⟩
    rw [e, mul_smul, mul_smul, smul_inv_smul, ← (r.mem R hR).2.2]
  by_cases a : x ∈ Gal K
  · exact key x a
  · obtain ⟨c', hc⟩ := hu.conj_ex
    obtain ⟨R, hR, j, s⟩ := key _ (hK.1.two c' (hu.conj_mem hc) x hx (hK.1.cx c' hc) a)
    exact ⟨R, hR, j, s.trans ⟨c', hu.conj_mem hc, by rw [← mul_smul, ← mul_assoc, conj_sq hc, one_mul]⟩⟩
lemma placeRepresentatives_lT (r : PlaceRepresentatives l K L T TL tt xx) (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (le : K ≤ L)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (hT : ∀ t ∈ T, (l : Zb) ∈ t)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ}
    (hψ : ∀ t ∈ T, ∀ j, IsHom (loc K t) (ψ t j))
    (eq : ∀ R ∈ TL, ∀ j, ∀ g ∈ Ine (((σ j)⁻¹ * xx R) • tt R) ⊓ Gal M,
      θ g = ψ (tt R) j (((σ j)⁻¹ * xx R)⁻¹ * g * ((σ j)⁻¹ * xx R))) :
    ∀ t ∈ T, ∀ s ∈ Gal K, ∃ π : Equiv.Perm (Fin c), ∀ j, ∀ g ∈ Ine (s • t) ⊓ Gal L,
      θ ((σ j)⁻¹ * g * σ j) = ψ t (π j) (s⁻¹ * g * s) := by
  intro t ht s hs
  obtain ⟨R, hR, y, hy, e⟩ := r.cov t ht s hs
  obtain ⟨a1, a2, a3⟩ := r.mem R hR
  have dK := mul_mem (mul_mem (inv_mem hs) (Gal_anti le hy)) a2
  have e1 : t = (s⁻¹ * y * xx R) • tt R := by rw [mul_smul, mul_smul, ← a3, ← e, inv_smul_smul]
  have et : tt R = t := rT.2 _ a1 _ ht ⟨_, Gal_anti inf_le_left dK, e1⟩
  have dl : s⁻¹ * y * xx R ∈ loc K t := Subgroup.mem_inf.2 ⟨by rw [et] at e1; exact e1.symm, dK⟩
  obtain ⟨π, hπ⟩ := harrisFields_exists_coset_perm h hy
  have inj : Function.Injective π := fun i j q => (harrisFields_inv_mul_mem_gal_iff h i j).1 (by
    have := mul_mem ((hπ i _).2 rfl) (inv_mem ((hπ j _).2 q))
    simpa [mul_assoc] using this)
  refine ⟨Equiv.ofBijective π (Finite.injective_iff_bijective.1 inj), fun j g hg => ?_⟩
  show _ = ψ t (π j) _
  have gM := ell _ (WeilDeligneTheory.A.max_smul (rT.1 t ht) s) (Same.nat ⟨s, hs, rfl⟩ (hT t ht)) (mem_local_of_mem_inertia₂ hg.1 hg.2)
  have g1 : y⁻¹ * g * y ∈ Gal Mt := by
    simpa using h.nor _ (Gal_anti (inf_le_left : kp L ≤ L) (inv_mem hy)) g gM
  have g2 := conj_mem_inertia_inf_gal₂ h (π j) (inv_conj_mem_inertia_of_smul (e ▸ hg.1 : g ∈ Ine (y • R))) g1
  have sg : s⁻¹ * g * s ∈ loc K t :=
    mem_local_of_mem_inertia₂ (inv_conj_mem_inertia_of_smul hg.1) (mul_mem (mul_mem (inv_mem hs) (Gal_anti le hg.2)) hs)
  rw [show (σ j)⁻¹ * g * σ j = ((σ j)⁻¹ * y * σ (π j)) * ((σ (π j))⁻¹ * (y⁻¹ * g * y) * σ (π j)) *
    ((σ j)⁻¹ * y * σ (π j))⁻¹ by group, θ_conj h hθ ((hπ j _).2 rfl) g2.2,
    eq R hR (π j) _ (by rw [mul_smul, ← a3]; exact g2), et,
    show ((σ (π j))⁻¹ * xx R)⁻¹ * ((σ (π j))⁻¹ * (y⁻¹ * g * y) * σ (π j)) * ((σ (π j))⁻¹ * xx R) =
      (s⁻¹ * y * xx R)⁻¹ * ((s⁻¹ * g * s) * (s⁻¹ * y * xx R)) by group,
    hψ t ht _ _ (inv_mem dl) _ (mul_mem sg dl), hψ t ht _ _ sg _ dl, mul_left_comm,
    ← hψ t ht _ _ (inv_mem dl) _ dl, inv_mul_cancel, hom_one (hψ t ht _), mul_one]
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
theorem theta_ex (e : ℕ) (h : HarrisFieldsEveryRank c L M Mt L₂ σ) (hK : Fd K) (le : K ≤ L) {T : Finset (Ideal Zb)}
    {D Z : Set (Ideal Zb)} (hD : IsSplitPlaceSetAwayFromEll l K D) (hZ : IsSplitPlaceSetAwayFromEll l K Z) (dz : Disjoint D Z)
    (rT : GreenbergWilesCohomology.Reps (kp K) T) (cov : ∀ P : Ideal Zb, P.IsMaximal → ((l : Zb) ∈ P ↔ ¬ GreenbergWilesCohomology.Out (kp K) T P))
    (sT : ∀ t ∈ T, Spl K t) {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ}
    {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    (hψ : ∀ b, ∀ t ∈ T, ∀ j, IsRep (loc K t) (c1 (ψ b t j)) ∧ PadicHodge.cris 1 l K t (c1 (ψ b t j)) ∧
      (PadicHodge.deRhamWithHodgeTateWeights 1 l K t (c1 (ψ b t j)) fun τ => {v b t j τ}) ∧
      ∀ g ∈ Ine t ⊓ Gal K, red (c1 (ψ b t j)) g = red (c1 (ψ true t j)) g)
    (ell : ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → loc L P ≤ Gal Mt)
    (out : ∀ P : Ideal Zb, P.IsMaximal → P ∉ D → Ine P ⊓ Gal L ≤ Gal Mt)
    (ns : ∀ P ∈ D, IsNonsplitIn L M L₂ σ P) (hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c) :
    ∃ θ : Bool → G → (Ol l)ˣ, (∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b)) ∧
      (∀ P ∈ D, ∀ g ∈ Ine P ⊓ Gal M, θ true g = θ false g) ∧
      (∀ P ∈ Z, ∀ b, ∀ g ∈ Ine P ⊓ Gal M, θ b g = 1) ∧ ∀ g, ru l (θ false g) = ru l (θ true g) := by
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have KM := le.trans h.le
  have lT : ∀ t ∈ T, (l : Zb) ∈ t := fun t ht => (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)
  obtain ⟨TL, tt, xx, r⟩ := placeRepresentatives_ex (l := l) (K := K) fL fun t ht => ⟨rT.1 t ht, lT t ht⟩
  obtain ⟨BD, hBD⟩ := hD.fin
  obtain ⟨BZ, hBZ⟩ := hZ.fin
  have dv : ∀ P ∈ D ∪ Z, P.IsMaximal ∧ Spl K P ∧ (l : Zb) ∉ P := fun P hP =>
    hP.elim (fun a => ⟨hD.max P a, hD.spl P a, hD.ne P a⟩) fun a => ⟨hZ.max P a, hZ.spl P a, hZ.ne P a⟩
  obtain ⟨U, u1, u2, u3⟩ := reps_ex (kp M) (totallyReal_maximalRealSubfield₂ M).1 (D ∪ Z) (BD ∪ BZ) fun P hP => ⟨(dv P hP).1, fun o =>
    hP.elim (fun a => hBD P a fun p q => o p (Finset.mem_union_left _ q))
      fun a => hBZ P a fun p q => o p (Finset.mem_union_right _ q)⟩
  choose! φ φ1 φ2 using fun u (hu : u ∈ D) => exists_isRep_wc (l := l) h (hD.max u hu) (ns u hu) (hp u hu)
  let y : TL × Fin c → G := fun i => (σ i.2)⁻¹ * xx i.1
  have yK : ∀ i, y i ∈ Gal K := fun i => mul_mem (inv_mem (Gal_anti le (harrisFields_rep_mem_gal h i.2))) (r.mem _ i.1.2).2.1
  have tT : ∀ i : TL × Fin c, tt i.1 ∈ T := fun i => (r.mem _ i.1.2).1
  have yl : ∀ i, (l : Zb) ∈ y i • tt i.1 := fun i => Same.nat ⟨_, yK i, rfl⟩ (lT _ (tT i))
  have ym : ∀ i, (y i • tt i.1).IsMaximal := fun i => WeilDeligneTheory.A.max_smul (rT.1 _ (tT i)) _
  let P : (TL × Fin c) ⊕ U → Ideal Zb := Sum.elim (fun i => y i • tt i.1) fun u => u.1
  let ψ' : Bool → (TL × Fin c) ⊕ U → G → (Ol l)ˣ := fun b => Sum.elim
    (fun i g => ψ b (tt i.1) i.2 ((y i)⁻¹ * g * y i)) fun u => if u.1 ∈ D then φ u.1 else fun _ => 1
  have cj : ∀ i, ∀ g ∈ Gal M, (y i)⁻¹ * g * y i ∈ Gal K := fun i g hg =>
    mul_mem (mul_mem (inv_mem (yK i)) (Gal_anti KM hg)) (yK i)
  obtain ⟨θ, t1, t2⟩ := exists_congruent_polarised_characters h.fdM P ψ' e
    (by
      rintro (i | u)
      · exact ⟨ym i, hu.spl_mono hK h.fdM KM (spl_smul hK (Gal_anti inf_le_left (yK i)) (sT _ (tT i)))⟩
      · exact ⟨u1.1 _ u.2, hu.spl_mono hK h.fdM KM (dv _ (u2 _ u.2)).2.1⟩)
    (by
      rintro (i | u) (i' | u') s
      · obtain ⟨a, b⟩ := placeRepresentatives_inj r h hK le rT (fun t ht => ⟨lT t ht, sT t ht⟩) ell i.1.2 i'.1.2 s
        exact congrArg _ (Prod.ext (Subtype.ext a) b)
      · exact ((dv _ (u2 _ u'.2)).2.2 (Same.nat s (yl i))).elim
      · exact ((dv _ (u2 _ u.2)).2.2 (Same.nat s.symm (yl i'))).elim
      · exact congrArg _ (Subtype.ext (u1.2 _ u.2 _ u'.2 s)))
    (fun Q hQ hl => by
      have nP := (cov Q hQ).1 hl
      simp only [GreenbergWilesCohomology.Out, not_forall, not_not] at nP
      obtain ⟨t, ht, x, hx, rfl⟩ := nP
      obtain ⟨R, hR, j, s⟩ := placeRepresentatives_cov r h hK ht hx
      exact ⟨.inl (⟨R, hR⟩, j), s⟩)
    (by
      rintro b (i | u)
      · have a := hψ b _ (tT i) i.2
        have ra : IsRep (loc M (y i • tt i.1)) (c1 fun g => ψ b (tt i.1) i.2 ((y i)⁻¹ * g * y i)) :=
          c1_conj_rep a.1 fun g hg => Subgroup.mem_inf.2 ⟨dec_conj hg.1, cj i g hg.2⟩
        exact ⟨ra, fun _ => (exists_conjugate_character_on_inertia KM (yK i) (ym i) (yl i) a.1 a.2.1 a.2.2.1 ra fun _ _ => rfl).1⟩
      · refine ⟨?_, fun z => ((dv _ (u2 _ u.2)).2.2 z).elim⟩
        show IsRep (loc M u.1) (c1 (if u.1 ∈ D then φ u.1 else fun _ => 1))
        split_ifs with a
        · exact φ1 _ a
        · exact c1_rep (fun _ _ _ _ => by simp) continuousOn_const)
    (by
      rintro (i | u) g hg
      · exact red_c1.1 ((hψ false _ (tT i) i.2).2.2.2 _ ⟨inv_conj_mem_inertia_of_smul hg.1, cj i g hg.2⟩)
      · rfl)
  have hθ := fun b => c1_hom (t1 b).1
  have gK : ∀ g ∈ Gal (kp M), g⁻¹ ∈ Gal (kp K) := fun g hg => inv_mem (Gal_anti (hu.totally_real_subfield_mono KM) hg)
  have tU : ∀ b, ∀ u ∈ U, ∀ x ∈ Ine u ⊓ Gal M, θ b x = (if u ∈ D then φ u else fun _ => 1) x :=
    fun b u hu => (t1 b).2.2 (.inr ⟨u, hu⟩)
  refine ⟨θ, fun b => ⟨h, le, ell, out, (t1 b).1, (t1 b).2.1, fun Q hQ => ?_,
    placeRepresentatives_lT r h le rT lT ell (hθ b) (fun t ht j => c1_hom (hψ b t ht j).1)
      fun R hR j => (t1 b).2.2 (.inl (⟨R, hR⟩, j))⟩, fun Q hQ x hx => ?_, fun Q hQ b x hx => ?_, t2⟩
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inl hQ)
    have uD : u ∈ D := by simpa using hD.inv _ hQ _ (gK g hg)
    exact wild_of h (hθ b) (t1 b).2.1 (hD.max u uD) (hD.ne u uD) hg (ns u uD) (ns _ hQ) (φ2 u uD)
      fun x hx => by rw [tU b u hu x hx, if_pos uD]
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inl hQ)
    exact (eq_conj h.fdM (hθ true) (hθ false) (t1 true).2.1 (t1 false).2.1 (u1.1 u hu) (dv u (u2 u hu)).2.2
      hg hx).1 fun x hx => by rw [tU _ u hu x hx, tU _ u hu x hx]
  · obtain ⟨u, hu, g, hg, rfl⟩ := u3 Q (.inr hQ)
    have uZ : u ∈ Z := by simpa using hZ.inv _ hQ _ (gK g hg)
    exact (eq_conj h.fdM (hθ b) (hθ b) (t1 b).2.1 (t1 b).2.1 (u1.1 u hu) (dv u (u2 u hu)).2.2
      hg hx).2 fun x hx => by rw [tU _ u hu x hx, if_neg (Set.disjoint_right.1 dz uZ)]
end
end AutomorphyLifting.E.HarrisInducedRep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
theorem nbar_ex (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hr : IsRep (Gal M) (c1 θ)) :
    ∃ N : Fld, FiniteDimensional ℚ N ∧
      ∀ x, x ∈ Gal N ↔ x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1 := by
  have hθ := c1_hom hr
  have cj : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Mt, g⁻¹ * x * g ∈ Gal M := fun g hg x hx =>
    Gal_anti (harrisFields_inducing_le_top h) (by simpa using h.nor _ (inv_mem hg) x hx)
  let H : Subgroup G :=
    { carrier := {x | x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1}
      mul_mem' := fun {a b} ha hb => ⟨mul_mem ha.1 hb.1, fun g hg => by
        rw [show g⁻¹ * (a * b) * g = (g⁻¹ * a * g) * (g⁻¹ * b * g) by group,
          hθ _ (cj g hg a ha.1) _ (cj g hg b hb.1), map_mul, ha.2 g hg, hb.2 g hg, one_mul]⟩
      one_mem' := ⟨one_mem _, fun g _ => by simp [hom_one hθ]⟩
      inv_mem' := fun {a} ha => ⟨inv_mem ha.1, fun g hg => by
        have := congrArg (ru l) (hθ _ (cj g hg a ha.1) _ (cj g hg _ (inv_mem ha.1)))
        rw [show g⁻¹ * a * g * (g⁻¹ * a⁻¹ * g) = 1 by group, hom_one hθ, map_mul, ha.2 g hg, one_mul,
          map_one] at this
        exact this.symm⟩ }
  obtain ⟨N₁, f1, h1⟩ := exists_finite_field_ru_eq_one h.fdM.1.fd hr
  have fMt := (harrisFields_fd_top h).1.fd
  obtain ⟨N₀, f0, le0, n0⟩ := exists_normal (N₁ ⊔ Mt)
  obtain ⟨N, fN, e⟩ := fld_of_sub H f0 fun x hx => ⟨Gal_anti (le_sup_right.trans le0) hx, fun g _ =>
    (h1 _ (Gal_anti (le_sup_left.trans le0) (by simpa using n0 g⁻¹ x hx))).2⟩
  exact ⟨N, fN, fun x => by rw [e]; rfl⟩
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
lemma exists_red_ind_apply_ne_zero_everyRank (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {X : Fld}
    (htr : ∀ x ∈ Gal L, ∃ y ∈ Gal Mt, y⁻¹ * x ∈ Gal X) (i j : Fin c) :
    ∃ g ∈ Gal L ⊓ Gal X, (red (ind h hθ) g).val j i ≠ 0 ∧
      ∀ j', j' ≠ j → (red (ind h hθ) g).val j' i = 0 := by
  have MtM := Gal_anti (harrisFields_inducing_le_top h)
  have norL : ∀ a ∈ Gal L, ∀ x ∈ Gal Mt, a * x * a⁻¹ ∈ Gal Mt := fun a ha x hx =>
    h.nor a (Gal_anti (inf_le_left : kp L ≤ L) ha) x hx
  obtain ⟨y, hy, hyc⟩ := htr (σ j * (σ i)⁻¹) (mul_mem (harrisFields_rep_mem_gal h j) (inv_mem (harrisFields_rep_mem_gal h i)))
  set g := y⁻¹ * (σ j * (σ i)⁻¹)
  have gL : g ∈ Gal L := mul_mem (inv_mem (harrisFields_gal_top_le_gal_base h hy)) (mul_mem (harrisFields_rep_mem_gal h j) (inv_mem (harrisFields_rep_mem_gal h i)))
  have e : (σ j)⁻¹ * g * σ i = (σ j)⁻¹ * y⁻¹ * (σ j)⁻¹⁻¹ := by simp only [g]; group
  have m : (σ j)⁻¹ * g * σ i ∈ Gal M := e ▸ MtM (norL _ (inv_mem (harrisFields_rep_mem_gal h j)) _ (inv_mem hy))
  refine ⟨g, ⟨gL, hyc⟩, ?_, fun j' ne => ?_⟩
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply, if_pos m]
    exact res_unit _
  · rw [red_val, ind_val h hθ gL]
    simp only [indA, Matrix.of_apply]
    rw [if_neg, map_zero]
    intro z
    exact ne ((harrisFields_inv_mul_mem_gal_iff h j' j).1 (by
      have e' : (σ j')⁻¹ * σ j = ((σ j')⁻¹ * g * σ i) * ((σ j)⁻¹ * g * σ i)⁻¹ := by group
      rw [e']; exact mul_mem z (inv_mem m)))
theorem irr_up (h : HarrisFieldsEveryRank c L M Mt L₂ σ) {θ : G → (Ol l)ˣ} (hθ : IsHom (Gal M) θ) {L' X Nb : Fld}
    {σ' : Fin c → G} (h' : HarrisFieldsEveryRank c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (hθ' : IsHom (Gal (M ⊔ L')) θ)
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {P : Ideal Zb} (hlP : (l : Zb) ∉ P)
    (hw : Wild L M Mt L₂ σ θ P) (pX : Ine P ≤ Gal X)
    (nb : ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ (g⁻¹ * x * g)) = 1)
    (dj : LinearlyDisjointFromGalois L L' (X ⊔ Nb)) (htr : ∀ x ∈ Gal L', ∃ y ∈ Gal (Mt ⊔ L'), y⁻¹ * x ∈ Gal X) :
    Irr (Gal L' ⊓ Gal X) (red (ind h' hθ')) := by
  have MM := Gal_anti (harrisFields_inducing_le_top h)
  have σk : ∀ j, σ j ∈ Gal (kp L) := fun j => Gal_anti (inf_le_left : kp L ≤ L) (harrisFields_rep_mem_gal h j)
  have cj : ∀ j, ∀ x ∈ Gal Mt, (σ j)⁻¹ * x * σ j ∈ Gal M := fun j x hx =>
    MM (by simpa using h.nor _ (inv_mem (σk j)) x hx)
  refine irr_sep (Gal (Mt ⊔ L') ⊓ Gal X : Subgroup G) (fun x hx => ⟨Gal_sup_le_right hx.1, hx.2⟩)
    (fun x hx i j ij => ?_) (fun i j ij => ?_) (exists_red_ind_apply_ne_zero_everyRank h' hθ' htr)
  · rw [red_val, ind_diag_val h' hθ' hx.1, if_neg ij, map_zero]
  · obtain ⟨x, hx, ne⟩ := ind_sep h hθ hlP hw i j ij
    obtain ⟨y, hy, u⟩ := dj x (harrisFields_gal_top_le_gal_base h hx.2)
    obtain ⟨u1, u2⟩ := nb _ (Gal_sup_le_right u)
    have yM : y ∈ Gal Mt := by simpa using mul_mem (Subgroup.mem_inf.1 hx).2 (inv_mem u1)
    have yX : y ∈ Gal X := by simpa using mul_mem (pX hx.1) (inv_mem (Gal_sup_le_left u))
    have y' : y ∈ Gal (Mt ⊔ L') := mem_Gal_sup.2 ⟨yM, hy⟩
    have key : ∀ a, (red (ind h' hθ') y).val a a = (red (ind h hθ) x).val a a := fun a => by
      rw [red_val, red_val, ind_diag_val h' hθ' y', ind_diag_val h hθ hx.2, if_pos rfl, if_pos rfl,
        show (σ' a)⁻¹ * y * σ' a = ((σ' a)⁻¹ * σ a) * ((σ a)⁻¹ * y * σ a) * ((σ' a)⁻¹ * σ a)⁻¹ by group,
        θ_conj h hθ (MM (hσ a).2) (cj a y yM),
        show (σ a)⁻¹ * x * σ a = ((σ a)⁻¹ * y * σ a) * ((σ a)⁻¹ * (y⁻¹ * x) * σ a) by group,
        hθ _ (cj a y yM) _ (cj a _ u1), Units.val_mul, map_mul]
      have : IsLocalRing.residue (Ol l) (θ ((σ a)⁻¹ * (y⁻¹ * x) * σ a) : Ol l) = 1 :=
        congrArg Units.val (u2 _ (σk a))
      rw [this, mul_one]
    exact ⟨y, ⟨y', yX⟩, by rw [key, key]; exact ne⟩
theorem dat_sup_empty_everyRank {L' : Fld} {σ' : Fin c → G} (h' : HarrisFieldsEveryRank c L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ') (le : L ≤ L')
    (hσ : ∀ j, σ' j ∈ Gal L' ∧ (σ' j)⁻¹ * σ j ∈ Gal Mt) {D : Set (Ideal Zb)} (sD : ∀ P ∈ D, loc L' P ≤ Gal Mt)
    {e : ℕ} {T : Finset (Ideal Zb)} {ψ : Ideal Zb → Fin c → G → (Ol l)ˣ} {θ : G → (Ol l)ˣ}
    (hT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t) (d : Dat e K T ψ D L M Mt L₂ σ θ) :
    Dat e K T ψ ∅ L' (M ⊔ L') (Mt ⊔ L') (L₂ ⊔ L') σ' θ := by
  have h := d.har
  have MM := Gal_anti (harrisFields_inducing_le_top h)
  refine ⟨h', d.le.trans le, fun P hP hl g hg => mem_Gal_sup.2 ⟨d.ell P hP hl (hu.loc_anti le P hg), hg.2⟩,
    fun P hP _ g hg => mem_Gal_sup.2 ⟨?_, hg.2⟩,
    hu.isRep_mono Gal_sup_le_left d.rep, fun s hs sn g hg => d.pol s (Gal_anti (hu.totally_real_subfield_mono le_sup_left) hs)
      (fun z => sn (hu.cm_key h.fdM h'.fdM le_sup_left ⟨hs, z⟩)) g (Gal_sup_le_left hg),
    fun P hP => hP.elim, fun t ht s hs => ?_⟩
  · by_cases n : P ∈ D
    · exact sD P n (mem_local_of_mem_inertia₂ hg.1 hg.2)
    · exact d.out P hP n ⟨hg.1, Gal_anti le hg.2⟩
  · obtain ⟨π, hπ⟩ := d.lT t ht s hs
    refine ⟨π, fun j g hg => ?_⟩
    have gM := d.ell _ (WeilDeligneTheory.A.max_smul (hT t ht).1 s) (Same.nat ⟨s, hs, rfl⟩ (hT t ht).2)
      (mem_local_of_mem_inertia₂ hg.1 (Gal_anti le hg.2))
    rw [← hπ j g ⟨hg.1, Gal_anti le hg.2⟩, show (σ' j)⁻¹ * g * σ' j =
      ((σ' j)⁻¹ * σ j) * ((σ j)⁻¹ * g * σ j) * ((σ' j)⁻¹ * σ j)⁻¹ by group,
      θ_conj h (c1_hom d.rep) (MM (hσ j).2) (conj_mem_inertia_inf_gal₂ h j hg.1 gM).2]
end
section
variable {l : ℕ} [Fact l.Prime] {c : ℕ} {K L M Mt L₂ : Fld} {σ : Fin c → G}
theorem kill0 (hFl : PolarisedDeformation.K.Fl) (hLo : PolarisedDeformation.K.Lo) (ι : Ql l ≃+* ℂ) (b₀ : Bool) {e : ℕ} {T : Finset (Ideal Zb)}
    {ψ : Bool → Ideal Zb → Fin c → G → (Ol l)ˣ} {v : Bool → Ideal Zb → Fin c → (Qb →+* Ql l) → ℤ}
    {w : Bool → Fin c → ℤ} {D Φ : Set (Ideal Zb)} {θ : Bool → G → (Ol l)ˣ}
    (I : ∀ b, CMTypeDataAtEll e K T (ψ b) (v b) (w b) Φ) (d : ∀ b, Dat e K T (ψ b) D L M Mt L₂ σ (θ b))
    (hD : IsSplitPlaceSetAwayFromEll l K D) (rq : ∀ g, ru l (θ false g) = ru l (θ true g))
    {X : Fld} (fX : FiniteDimensional ℚ X) (gX : GalOver (kp L) X) :
    ∃ L' Nb, FieldTower₃ L L' ∧ Fd L' ∧ LinearlyDisjointFromGalois (kp L) (kp L') X ∧ LinearlyDisjointFromGalois L L' (X ⊔ Nb) ∧
      (∀ b, ∀ x ∈ Gal Nb, x ∈ Gal Mt ∧ ∀ g ∈ Gal (kp L), ru l (θ b (g⁻¹ * x * g)) = 1) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = false → loc L P ≤ Gal L') ∧
      (∀ P ∈ D, loc L' P ≤ Gal Mt) ∧
      (∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∈ P → b₀ = true → loc L' P ≤ Gal Nb) ∧
      ∀ b, ∀ P : Ideal Zb, P.IsMaximal → (l : Zb) ∉ P → ∀ g ∈ Ine P ⊓ Gal (M ⊔ L'), θ b g = 1 := by
  have h := (d true).har
  have fL := h.fdL.1.fd
  have fM := h.fdM.1.fd
  have fMt := (harrisFields_fd_top h).1.fd
  have r := fun b => ram_ex hLo (I b) (d b) ι
  choose B hB using fun b => (r b).1
  obtain ⟨BD, hBD⟩ := hD.fin
  let B' := B true ∪ B false ∪ BD ∪ {l}
  choose N₁ f1 n1 using fun b => exists_normal_field_killing_ramification fM (c1_hom (d b).rep) B' (r b).2
  have := f1 true
  have := f1 false
  obtain ⟨Ns, fs, ls, ns⟩ := exists_normal (N₁ true ⊔ N₁ false ⊔ Mt)
  have ls' : ∀ b, N₁ b ≤ Ns := fun b => by
    cases b
    exacts [(le_sup_right.trans le_sup_left).trans ls, (le_sup_left.trans le_sup_left).trans ls]
  obtain ⟨Nb, fb, nb⟩ := nbar_ex h (d true).rep
  have nbn : ∀ g ∈ Gal (kp L), ∀ x ∈ Gal Nb, g * x * g⁻¹ ∈ Gal Nb := fun g hg x hx =>
    (nb _).2 ⟨h.nor g hg x ((nb x).1 hx).1, fun g' hg' => by
      simpa [mul_assoc] using ((nb x).1 hx).2 _ (mul_mem (inv_mem hg) hg')⟩
  let N : Ideal Zb → Fld := fun P => if (l : Zb) ∈ P then (if b₀ = true then Nb else L) else Ns
  obtain ⟨L', a1, a2, a3, a4, a5⟩ := exists_disjoint_field_with_local_groups hFl h.fdL (X := X ⊔ Nb) inferInstance
    ⟨gX.1.trans le_sup_left, fun g hg x hx => mem_Gal_sup.2
      ⟨gX.2 g hg x (Gal_sup_le_left hx), nbn g hg x (Gal_sup_le_right hx)⟩⟩ B' N
    (fun P => by
      have : N P = L ∨ N P = Nb ∨ N P = Ns := by simp only [N]; split_ifs <;> simp
      rcases this with q | q | q <;> rw [q] <;> assumption)
    (fun P g hg x => by
      simp only [N]; split_ifs
      exacts [nbn g hg x, conj_mem_gal_of_cm₃ h.fdL.1 hg, ns g x])
    (fun P g hg => by
      have : (l : Zb) ∈ g • P ↔ (l : Zb) ∈ P :=
        ⟨Same.nat (Same.symm ⟨g, hg, rfl⟩), Same.nat ⟨g, hg, rfl⟩⟩
      simp only [N, this])
  have oD : ∀ P ∈ D, ¬ Off B' P := fun P hP o => hBD P hP fun p q => o p (by simp [B', q])
  have ol : ∀ P : Ideal Zb, (l : Zb) ∈ P → ¬ Off B' P := fun P hP o => o l (by simp [B']) Fact.out hP
  refine ⟨L', Nb, a1, a2, disj_mono a3 le_sup_left, a4, fun b x hx => ⟨((nb x).1 hx).1, fun g hg => ?_⟩,
    fun P p1 p2 p3 x hx => ?_, fun P hP x hx => ?_, fun P p1 p2 p3 x hx => ?_, fun b P hP nl x hx => ?_⟩
  · have := ((nb x).1 hx).2 g hg
    cases b
    · rw [rq, this]
    · exact this
  · refine ((a5 P p1 (ol P p2) x).2 ⟨hx, ?_⟩).2
    have : N P = L := by simp [N, p2, p3]
    rw [this]; exact hx.2
  · have := ((a5 P (hD.max P hP) (oD P hP) x).1 hx).2
    simp only [N, if_neg (hD.ne P hP)] at this
    exact Gal_anti (le_sup_right.trans ls) this
  · have : N P = Nb := by simp [N, p2, p3]
    rw [← this]; exact ((a5 P p1 (ol P p2) x).1 hx).2
  · have xM : x ∈ Ine P ⊓ Gal M := ⟨hx.1, Gal_sup_le_left hx.2⟩
    by_cases o : Off B' P
    · exact hB b P hP (fun p q => o p (by cases b <;> simp [B', q])) x xM
    · have := ((a5 P hP o x).1 (mem_local_of_mem_inertia₂ hx.1 (Gal_sup_le_right hx.2))).2
      simp only [N, if_neg nl] at this
      exact n1 b Ns (ls' b) ns P hP nl o x xM this
lemma fil_cast [NumberField M] {L₃ : Fld} (q : L₂ = L₃) {ι e Φ w D θ} {W : Rep c (Ol l)} {χ}
    (f : Fil L M Mt L₂ σ ι e Φ w D θ W χ) : Fil L M Mt L₃ σ ι e Φ w D θ W χ := q ▸ f
lemma harrisFieldsEveryRank_congr {L₃ : Fld} (q : L₂ = L₃) (f : HarrisFieldsEveryRank c L M Mt L₂ σ) : HarrisFieldsEveryRank c L M Mt L₃ σ := q ▸ f
end
end AutomorphyLifting.E.HarrisInducedRep
end
end
section

open scoped Classical Pointwise Matrix
open CharactersWithLocalConditions AutomorphyLiftingStatement NumberField
open AutomorphicRepresentationsGL (Cusp)

noncomputable section
namespace AutomorphyLifting.E.HarrisInducedRep
open PolarisedDeformation PolarisedDeformation.hf

theorem _root_.AutomorphyLifting.E.T.harrisInducedUnramifiedEveryRank_of_abelianExtension (hLo : PolarisedDeformation.K.Lo) (hFl : PolarisedDeformation.K.Fl) (hF : AutomorphyLifting.E.T.AbelianExtensionOfDegreeExists) : AutomorphyLifting.E.T.HarrisInducedUnramifiedEveryRank := by
  intro l c e _ b₀ K X ι Φ T w v ψ oc cm tΦ lc hK fX gX rT cov sT wt hψ
  have fK := hK.1.fd
  have nK := hu.nf hK
  obtain ⟨D, M, σ, hD, nD, aD, d3, h, ell, out⟩ := hF l c K X oc hK fX gX
  have h0 : IsSplitPlaceSetAwayFromEll l K ∅ := ⟨by simp, by simp, by simp, ⟨∅, by simp⟩, by simp⟩
  have ns : ∀ P ∈ D, IsNonsplitIn K M K σ P := fun P hP => ⟨inf_le_right, fun j => by
    obtain ⟨g, hg, hm⟩ := (aD P hP).2.2 j
    exact ⟨g, mem_local_of_mem_inertia₂ hg (Gal_sup_le_left ((aD P hP).2.1 (Ine_le_Dec P hg))), hm⟩⟩
  have hp : ∀ P ∈ D, ∃ p : ℕ, p.Prime ∧ (p : Zb) ∈ P ∧ p.Coprime c := fun P hP => by
    have := hD.max P hP
    obtain ⟨p, pp, pP⟩ := exists_prime_under P
    refine ⟨p, pp, pP, (Nat.Prime.coprime_iff_not_dvd pp).2 fun q => (aD P hP).1 ?_⟩
    obtain ⟨k, rfl⟩ := q
    rw [Nat.cast_mul]
    exact Ideal.mul_mem_right _ _ pP
  have I : ∀ b, CMTypeDataAtEll e K T (ψ b) (v b) (w b) Φ := fun b =>
    ⟨hK, cov, fun t ht j => ⟨(hψ b t ht j).1, (hψ b t ht j).2.1, (hψ b t ht j).2.2.1⟩, wt b, cm, tΦ⟩
  obtain ⟨θ, d, -, -, rq⟩ := theta_ex e h hK le_rfl hD h0 (by simp) rT cov sT hψ ell out ns hp
  have fMt := (harrisFields_fd_top h).1.fd
  obtain ⟨L', Nb, tw', fd', e1, e2, nb, k1, k2, k3, k4⟩ := kill0 hFl hLo ι b₀ I d hD rq
    (X := X ⊔ M) inferInstance ⟨(inf_le_left.trans h.le).trans le_sup_right, fun g hg x hx =>
      mem_Gal_sup.2 ⟨gX.2 g hg x (Gal_sup_le_left hx), h.nor g hg x (Gal_sup_le_right hx)⟩⟩
  have le' := hu.le_of_fieldTower₂ tw'
  have e3 := disj_mono e2 le_sup_left
  obtain ⟨σ', h', hσ⟩ := exists_harrisFieldsEveryRank_sup h fd' le' (disj_mono e3 le_sup_right)
  have lT : ∀ t ∈ T, t.IsMaximal ∧ (l : Zb) ∈ t := fun t ht =>
    ⟨rT.1 t ht, (cov t (rT.1 t ht)).2 fun o => o t ht (Same.refl _ _)⟩
  have d' := fun b => dat_sup_empty_everyRank h' le' hσ k2 lT (d b)
  have nM := hu.nf h'.fdM
  choose χ hχ using fun b => fil_of hLo (I b) (d' b) h0 ι fun P hP _ => k4 b P hP
  have dM : LinearlyDisjointFromGalois K (M ⊔ L') X := fun g hg => by
    obtain ⟨x, hx, m1⟩ := d3 g hg
    obtain ⟨y, hy, m2⟩ := e3 x (harrisFields_gal_top_le_gal_base h hx)
    refine ⟨y, mem_Gal_sup.2 ⟨by simpa using mul_mem hx (inv_mem (Gal_sup_le_right m2)), hy⟩, ?_⟩
    simpa [mul_assoc] using mul_mem (Gal_sup_le_left m2) m1
  have E : K ⊔ L' = L' := sup_eq_right.2 le'
  refine ⟨L', M ⊔ L', nM, σ', θ, fun b => ind (d' b).har (c1_hom (d' b).rep), χ,
    tw', disj_mono e1 le_sup_left, disj_mono e3 le_sup_left, dM,
    harrisFieldsEveryRank_congr E h',
    fun hb P hP hl => k1 P hP hl hb,
    fun hb P hP hl b g hg => red_one _ _ ((d' true).ell P hP hl hg) fun j =>
      (nb b g (k3 P hP hl hb hg)).2 _ (Gal_anti (inf_le_left.trans le') (hσ j).1),
    fun g hg => red_eq _ _ _ rq hg, fun b => ⟨fil_cast E (hχ b), ?_,
      ⟨(residualInducedHom (d' b).har (c1_hom (d' b).rep)).range, finite_range_residualInducedHom _ _ (c1_cont (d' b).rep),
        not_dvd_card_range_residualInducedHom _ _ (c1_cont (d' b).rep) rfl lc, fun g hg => ⟨⟨g, hg⟩, rfl⟩⟩, fun P hP s hs => ?_⟩⟩
  · obtain ⟨P, hP⟩ := nD
    exact irr_up h (c1_hom (d b).rep) _ _ hσ (hD.ne P hP) ((d b).wild P hP)
      (fun x hx => Gal_sup_le_right ((aD P hP).2.1 (Ine_le_Dec P hx))) (nb b)
      (disj_mono e2 (sup_le_sup_right le_sup_left _)) fun x hx => dM x (Gal_anti le' hx)
  · obtain ⟨π, hπ⟩ := (d' b).lT P hP s hs
    exact ⟨fun j x => θ b ((σ' j)⁻¹ * x * σ' j), π, fun g hg => ind_diag _ _ ((d' b).ell _
      (WeilDeligneTheory.A.max_smul (lT P hP).1 s) (Same.nat ⟨s, hs, rfl⟩ (lT P hP).2) hg), hπ⟩


end AutomorphyLifting.E.HarrisInducedRep

end
end
