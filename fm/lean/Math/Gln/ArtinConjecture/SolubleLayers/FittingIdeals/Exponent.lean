import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Exponent.SemilinearOperator
noncomputable section
namespace ArtinSoluble.R.Iota
open Setting DiscreteCohomology Exponent
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {T : D.Tower} {B : D.Layer}
  {A V : Type} [CommRing A] [AddCommGroup V] [Module A V] {ρ : Representation A D.GK V}
  {lam : ℤ_[p]ˣ} {𝔫 : Ideal A} {I : Iota T lam 𝔫 ρ} {e : V ≃ₗ[A] (ZMod p → A ⧸ 𝔫)}

theorem _root_.ArtinSoluble.R.Exponent.fg_of_rational (hp : (p : A) ∈ 𝔫) {Q : Type} [Fintype Q]
    (M : Submodule A (Q → A ⧸ 𝔫)) (h : ∀ φ : A ⧸ 𝔫 →+ A ⧸ 𝔫, ∀ m ∈ M, φ ∘ m ∈ M) : M.FG := by
  classical
  have _ : Module (ZMod p) (A ⧸ 𝔫) := AddCommGroup.zmodModule fun x => by
    rw [nsmul_eq_mul, ← map_natCast (Ideal.Quotient.mk 𝔫), Ideal.Quotient.eq_zero_iff_mem.2 hp, zero_mul]
  obtain ⟨s, ⟨β⟩⟩ := Module.Basis.exists_basis (ZMod p) (A ⧸ 𝔫)
  refine Submodule.fg_def.2 ⟨M ∩ Set.range fun (f : Q → ZMod p) q => f q • (1 : A ⧸ 𝔫),
    (Set.finite_range _).inter_of_right _, le_antisymm (Submodule.span_le.2 fun _ h => h.1) fun m hm => ?_⟩
  choose a ha using fun i => Ideal.Quotient.mk_surjective (β i)
  have : m = ∑ i ∈ Finset.univ.biUnion fun q => (β.repr (m q)).support,
      a i • fun q => β.repr (m q) i • (1 : A ⧸ 𝔫) := by
    funext q
    conv_lhs => rw [← β.linearCombination_repr (m q)]
    rw [Finset.sum_apply, Finsupp.linearCombination_apply, Finsupp.sum_of_support_subset _
      (Finset.subset_biUnion_of_mem (fun q => (β.repr (m q)).support) (Finset.mem_univ q)) _ (by simp)]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Pi.smul_apply, Algebra.smul_def (a i), Ideal.Quotient.algebraMap_eq, ha]
    simpa using (ZMod.map_smul (AddMonoidHom.mulLeft (β i)) (β.repr (m q) i) 1).symm
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span
    ⟨h ((β.coord i).smulRight (1 : A ⧸ 𝔫)).toAddMonoidHom m hm, _, rfl⟩)

theorem _root_.ArtinSoluble.R.Exponent.orzech {M N : Type} [AddCommGroup M] [Module A M] [AddCommGroup N]
    [Module A N] (a b : M →ₗ[A] N) [Module.Finite A (LinearMap.range b)]
    (h : ∀ z, a z ∈ LinearMap.range b) (k : ∀ z, a z = 0 → b z = 0) (z) (hz : b z = 0) : a z = 0 := by
  have := OrzechProperty.injective_of_surjective_of_injective
    ((LinearMap.ker a).liftQ (a.codRestrict _ h) (by simp))
    ((LinearMap.ker a).liftQ b.rangeRestrict fun z hz => Subtype.ext (k z hz))
    (LinearMap.ker_eq_bot.1 (Submodule.ker_liftQ_eq_bot _ _ _ (by simp)))
    fun ⟨_, z, hz⟩ => ⟨Submodule.Quotient.mk z, Subtype.ext hz⟩
  exact (Submodule.Quotient.mk_eq_zero (LinearMap.ker a)).1
    ((injective_iff_map_eq_zero _).1 this _ (Subtype.ext hz))

variable (hl : lam ≠ -1) (hB : T.Bot B) (F : ∀ B', T.Ext (pPlaces p) B B' → I.Full e B')
include hl hB F

theorem lam_eq_one (h𝔫 : 𝔫 ≠ ⊤) : lam = 1 := by
  obtain ⟨B', h, ψ, b, r, y, hy⟩ := exists_value hB F (e.symm 1)
  have := Ideal.Quotient.nontrivial_iff.2 h𝔫
  obtain ⟨x, hx⟩ := not_forall.1 fun H => by simpa [hy] using vanish_of_vanish F b r H y
  exact Units.ext ((isSemilinear hB F).lam_eq_one (fun H => hl (Units.ext H)) ⟨B', h, ψ, b, r, rfl, rfl⟩ hx)

theorem act_K1 (g : D.GK) (hg : (g : 𝔾 p) ∈ D.K1) (v : V) : ρ g v = v := by
  by_cases h𝔫 : 𝔫 = ⊤
  · simpa using (I.kills 1 (by simp [h𝔫]) (ρ g v)).trans (I.kills 1 (by simp [h𝔫]) v).symm
  obtain ⟨B', h, ψ, b, r, y, rfl⟩ := exists_value hB F v
  have tr := Exponent.trivialOn (F B' b)
  have z := I.cocycle r
  have cm : ∀ d ∈ D.K, (g : 𝔾 p)⁻¹ * d * g * d⁻¹ ∈ (B' ⊓ D.layerK1).U := fun d hd =>
    ⟨by simpa using b.bot.bottom.isAnticyclotomic.abelian _ (inv_mem g.2) d hd,
      show _ ∈ D.K1 by simpa [mul_assoc] using mul_mem (inv_mem hg) (D.conj_mem_K1 (D.K_le_F hd) hg)⟩
  have comm : ∀ a v, ρ g (ρ a v) = ρ a (ρ g v) := fun a v => by
    simpa using congrArg (ρ g) (tr (g⁻¹ * a * g * a⁻¹) (cm a a.2) (ρ a v)).symm
  obtain ⟨ψ', r'⟩ := (F B' b).total (fun x => ρ g (h x)) ⟨⟨z.1.1.comp₂ z.1.1 fun a _ => ρ g a,
    fun a c ha hc => by simp only [z.1.2 a c ha hc, map_add, comm a]⟩,
    fun w hw a h1 h2 => by simp [z.2 w hw a h1 h2]⟩
  obtain ⟨n, hn⟩ := I.conj r
  have s := hn 1 (by simp [lam_eq_one hl hB F h𝔫]) g g hg (by simp)
  have key : ∀ x : SplitFieldsFixingSubgroup T B, ψ (toK x) = ψ' (toK x) := fun x => by
    refine Eq.trans ?_ ((isSemilinear hB F).eq_of_eqOn (fun H => hl (Units.ext H))
      ⟨_, _, _, b, s, rfl, rfl⟩ ⟨_, _, _, b, r', rfl, rfl⟩ (x := MulAut.conjNormal (inc g) x) (x' := x)
      fun d hd => congrArg (ρ g) (Eq.trans ?_ ((isEquivariantFor_coeff tr z.1 (toGaloisGroupK_mem_layer x b)).inv tr
        ((inc g)⁻¹ * d * inc g * d⁻¹) (cm d hd) d))) <;>
      (congr 1; ext; simp [mul_assoc])
  simpa [add_neg_eq_zero] using vanish_of_vanish F b (I.add r' (I.smul (-1) r)) (by simp [key]) y

theorem act_eq (g : D.GK) (v : V) (j : ZMod p) : e (ρ g v) (D.act g j) = e v j := by
  have F₀ := F B hB.ext_self
  have rot : ∀ g : D.GK, (g : 𝔾 p) ∈ D.Kω → ∀ v j, e (ρ g v) (D.act g j) = e v j := by
    intro g hg v j
    obtain ⟨b, hb, r, -⟩ := hB.bottom.isAnticyclotomic.abelian.exists_rot (-D.rot g)
    lift b to D.GK using B.le_K hb
    rw [← F₀.act b hb, ← Module.End.mul_apply, ← map_mul, act_K1 hl hB F, D.act_Kω hg, r, neg_add_cancel_left]
    exact D.mem_K1.2 ⟨D.Kω.mul_mem (B.le_Kω hb) hg, by
      simp [D.rot_mul_Kω (B.le_Kω hb) (D.K_le_F g.2), r]⟩
  rcases Int.units_eq_one_or (D.ω g) with H | H
  · exact rot g (D.mem_Kω.2 ⟨g.2, H⟩) v j
  · simpa [D.act_mul (D.K_le_F D.σ_mem_K) (D.K_le_F g.2), F₀.act_σ] using
      rot (D.σK * g) (D.mem_Kω.2 ⟨(D.σK * g).2, by simp [H]⟩) v j

theorem vanish_iff {h ψ} (r : I.rel B h ψ) (x : D.GK) (x1 : (x : 𝔾 p) ∈ D.K1)
    (hx : ∀ B', T.Ext (pPlaces p) B B' → (x : 𝔾 p) ∈ B'.U) :
    (∀ g, h (g * x * g⁻¹) = 0) ↔ ∀ g, ψ (g * x * g⁻¹) = 0 := by
  have into : ∀ {h ψ}, I.rel B h ψ → (∀ g, h (g * x * g⁻¹) = 0) → ∀ g, ψ (g * x * g⁻¹) = 0 :=
    fun r H g => (isSemilinear hB F).eq_zero_of_eqOn (fun H => hl (Units.ext H))
      ⟨_, _, _, hB.ext_self, r, rfl, rfl⟩ (x := MulAut.conjNormal (inc g) ⟨inc x, x1, hx⟩)
      fun d hd => Eq.trans (by congr 1; ext; simp [mul_assoc]) (H (⟨d, hd⟩ * g))
  refine ⟨into r, fun H => ?_⟩
  have F₀ := F B hB.ext_self
  have tr := Exponent.trivialOn F₀
  set L := B ⊓ D.layerK1
  let Γ : Submodule A ((D.GK → V) × (D.GK → A ⧸ 𝔫)) :=
    ⟨⟨⟨{z | I.rel B z.1 z.2}, I.add⟩, F₀.coboundary 0 (zero_mem _)⟩, fun a _ => I.smul a⟩
  let y (q : L.Gal) := L.lift q * x * (L.lift q)⁻¹
  let a : Γ →ₗ[A] L.Gal → A ⧸ 𝔫 :=
    ⟨⟨fun z q => e (z.1.1 (y q)) 0, fun _ _ => by funext; simp⟩, fun _ _ => by funext; simp⟩
  let b : Γ →ₗ[A] L.Gal → A ⧸ 𝔫 := ⟨⟨fun z q => z.1.2 (y q), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  have ka : ∀ z, a z = 0 → ∀ g, z.1.1 (g * x * g⁻¹) = 0 := fun z hz g => by
    have eq := isEquivariantFor_coeff tr (I.cocycle z.2).1 (x := x) ⟨hx B hB.ext_self, x1⟩
    refine e.map_eq_zero_iff.1 (funext fun j => ?_)
    obtain ⟨t, ht, r, -⟩ := hB.bottom.isAnticyclotomic.abelian.exists_rot (-j)
    lift t to D.GK using B.le_K ht
    have e1 := (eq.inv tr (inc (L.lift (L.toGal (t * g)) * (t * g)⁻¹))
      ((L.toGal_eq_one (g := L.lift (L.toGal (t * g)) * (t * g)⁻¹)).1 (by simp [mul_assoc]))
      (inc (t * g))).trans (eq t ht (inc g))
    rw [← map_mul, inv_mul_cancel_right] at e1
    rw [← F₀.act t ht, r, neg_add_cancel]
    exact congr(e $e1.symm 0).trans (congrFun hz (L.toGal (t * g)))
  have rb : ∀ ψ ∈ B.chars A (A ⧸ 𝔫), (fun q => ψ (y q)) ∈ LinearMap.range b := fun ψ hψ =>
    let ⟨h, r⟩ := F₀.onto ψ hψ; ⟨⟨(h, ψ), r⟩, rfl⟩
  have ra : ∀ z, a z ∈ LinearMap.range b := fun z =>
    have c := I.cocycle z.2
    rb (fun g => e (z.1.1 g) 0) ⟨⟨(c.1.1.comp₂ c.1.1 fun v _ => e v 0).anti inf_le_left,
      fun g k hg hk => by simp [c.1.2 g k hg.1 hk.1, tr g hg]⟩,
      fun w hw g h1 h2 => by simp [c.2 w hw g h1 h2.1]⟩
  have : Module.Finite A (LinearMap.range b) := .of_fg <| fg_of_rational I.p_mem _ <| by
    rintro φ _ ⟨z, rfl⟩
    have c := I.char z.2
    exact rb (fun g => φ (z.1.2 g)) ⟨⟨c.1.1.comp₂ c.1.1 fun v _ => φ v,
      fun g k hg hk => by simp [c.1.2 g k hg hk]⟩, fun w hw g h1 h2 => by simp [c.2 w hw g h1 h2]⟩
  exact ka ⟨(h, ψ), r⟩ (orzech a b ra (fun z hz => funext fun q => into z.2 (ka z hz) _) _
    (funext fun q => H _))

theorem vanish_iff_of_mem_D {h ψ} (r : I.rel B h ψ) {v : Place p} (hv : v ∈ pPlaces p) (x : D.GK)
    (xD : (x : 𝔾 p) ∈ v.D) (xB : (x : 𝔾 p) ∈ B.U) :
    (∀ g, h (g * x * g⁻¹) = 0) ↔ ∀ g, ψ (g * x * g⁻¹) = 0 :=
  vanish_iff hl hB F r x (D.K1_split v hv ⟨xD, D.K_le_F x.2⟩) fun _ b => b.split v hv ⟨xD, xB⟩

end ArtinSoluble.R.Iota
