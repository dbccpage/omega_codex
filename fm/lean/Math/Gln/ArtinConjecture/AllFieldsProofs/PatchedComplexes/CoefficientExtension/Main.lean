import Gln.ArtinConjecture.AllFields.EveryField.PatchedComplexes.RegularPoints.DetectingPrimes
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Levels
import Gln.ArtinConjecture.AllFields.BaseChange.SelmerClasses.Links
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.CoefficientExtension.Dual
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.CoefficientExtension.Extension
import Gln.ArtinConjecture.AllFieldsProofs.PatchedComplexes.CoefficientExtension.Coefficients
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.ClassCombinationCoefficients
open ArtinSoluble ArtinSoluble.CA ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.RankInduction₂ ArtinAllFields.EF.Sh.RegularPoints Filter IsLocalRing Module Topology Function

section cont
variable {A X T : Type} [CommRing A] [AddCommGroup X] [Module A X] [TopologicalSpace T]

theorem isCont_of_discrete {K : Type} [TopologicalSpace K] [DiscreteTopology K] [Finite K] {κ : T → K} (hκ : Continuous κ) (φ : K → X) :
    IsCont A fun t => φ (κ t) :=
  ⟨Submodule.span A (Set.range φ), Submodule.fg_span (Set.finite_range φ), fun _ => Submodule.subset_span ⟨_, rfl⟩, fun n t => by
    filter_upwards [((isOpen_discrete {κ t}).preimage hκ).mem_nhds rfl] with t' h
    rw [show κ t' = κ t from h, sub_self]
    exact zero_mem _⟩
end cont

section triple
open ArtinAllFields.BaseChange₃ ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers Fld
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S : F.Lev} {A R : Type} [CommRing A] [CA.IsCNL A] [CommRing R] [Algebra A R]
  [CharP R p] {x : S.Λ →+* R} {b c e : F.G → R}

theorem chi_pKer {g : F.G} (h : ↑g ∈ EisensteinLadder.pKer S) : chi x g = 1 := by simp [chi_apply, EisensteinLadder.toCl_pKer h]

theorem triple_pKer (t : Triple S A (chi x) b c e) {z : F.G} (hz : ↑z ∈ EisensteinLadder.pKer S) : b z = 0 ∧ c z = 0 ∧ e z = 0 := by
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  have off : ∀ g ∈ inertiaOff F.G S.set, ↑g ∈ EisensteinLadder.pKer S := fun g ⟨_, a, m⟩ => EisensteinLadder.inertia_le_pKer a ⟨m, g.2⟩
  have pw {f : F.G → R} (f1 : f 1 = 0) (y : F.G) (add : ∀ n : ℕ, f (y * y ^ n) = f y + f (y ^ n)) : f (y ^ p) = 0 := by
    have : ∀ n : ℕ, f (y ^ n) = n * f y := fun n => by
      induction n with
      | zero => simp [f1]
      | succ n ih => rw [pow_succ', add, ih]; push_cast; ring
    rw [this, CharP.cast_eq_zero R p, zero_mul]
  let H : Subgroup F.G := hb.zeros ⊓ hc.zeros
  have cH : IsClosed (H : Set F.G) := hb.cont.isClosed_zero.inter hc.cont.isClosed_zero
  have bc {y : F.G} (hy : ↑y ∈ EisensteinLadder.pKer S) : b y = 0 ∧ c y = 0 :=
    mem_of_pKer cH (fun g m => ⟨hb.unr g m, hc.unr g m⟩) (fun y hy =>
      ⟨pw hb.one y fun n => by rw [hb.mul, chi_pKer hy, one_mul],
       pw hc.one y fun n => by rw [hc.mul, inv_apply, chi_pKer (by simpa using inv_mem hy), one_mul]⟩) hy
  let H2 : Subgroup F.G := ⟨⟨⟨{g | c g = 0 ∧ e g = 0}, fun x y => ⟨hc.zeros.mul_mem x.1 y.1, by rw [t.add _ y.1, x.2, y.2, add_zero]⟩⟩,
    hc.one, t.one⟩, fun x => ⟨hc.zeros.inv_mem x.1, by rw [t.neg x.1, x.2, neg_zero]⟩⟩
  have ce := mem_of_pKer (H := H2) (hc.cont.isClosed_zero.inter t.cont.isClosed_zero) (fun g m => ⟨hc.unr g m, t.unr g m⟩)
    (fun y hy => ⟨(bc (by simpa using pow_mem hy p)).2, pw t.one y fun n => t.add _ (bc (by simpa using pow_mem hy n)).2⟩) hz
  exact ⟨(bc hz).1, ce.1, ce.2⟩

def corner (x : S.Λ →+* R) (b c e : F.G → R) (g : F.G) : R := (chi x g - 1) ^ (p - 1) * (e g * (chi x g - 1) - b g * c g)

theorem corner_conj (t : Triple S A (chi x) b c e) (y g : F.G) : corner x b c e (y * g * y⁻¹) = corner x b c e g := by
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  simp only [corner, map_conj]
  congr 1
  rw [t.conj, hb.conj, hc.conj]
  linear_combination (chi x y * b g - (chi x g - 1) * b y) * c y * AuxiliaryPrimeTowers.mul_inv' (chi x) g - b g * c g * AuxiliaryPrimeTowers.mul_inv' (chi x) y

theorem corner_pKer (t : Triple S A (chi x) b c e) {z : F.G} (hz : ↑z ∈ EisensteinLadder.pKer S) (g : F.G) : corner x b c e (g * z) = corner x b c e g := by
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  obtain ⟨b0, c0, e0⟩ := triple_pKer t hz
  simp [corner, map_mul, chi_pKer hz, hb.mul, hc.mul, t.mul, b0, c0, e0]

theorem corner_comm (t : Triple S A (chi x) b c e) {k : F.G} (hk : k ∈ comm₂ S) (g : F.G) :
    corner x b c e (g * k) = corner x b c e g + (chi x g - 1) ^ p * e k := by
  obtain ⟨_, hb⟩ := t.fst
  obtain ⟨_, hc⟩ := t.snd
  rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero (chi x g - 1)]
  simp only [corner, map_mul, (chi_clKer x (comm₂_le hk)).1, hb.mul, hc.mul, t.mul, t.eq_zero_and_eq_zero_of_mem_comm hk, mul_one, mul_zero, add_zero, neg_zero]
  ring

theorem corner_tame {T : F.Lev} {θ} (H : IsTheta T (chi x) b c e θ) {w : Place p} (hw : w ∈ T) (n : w ∉ S) {g : F.G} (hg : ↑g ∈ w.D) :
    corner x b c e g = (chi x g - 1) ^ p * θ (T.loc w g) := by
  obtain ⟨s, k⟩ := H.tame (S := S) hw n
  obtain ⟨k1, k2⟩ := k g hg
  rw [← pow_sub_one_mul (Fact.out : p.Prime).ne_zero (chi x g - 1), corner, k2, k1]
  ring

end triple

open ArtinAllFields.BaseChange₃ ArtinAllFields.BaseChange₃.AuxiliaryPrimeTowers Fld in
theorem far_link {p : ℕ} [Fact p.Prime] {D : Setting p} {A : D.Cls} {S : D.K.Lev} {𝔭 : Ideal S.Λ} (lev : D.IsLevel A.set S) (hS : S.Large)
    (h𝔭 : IsSimple S 𝔭) (h : S.zeta' ∈ 𝔭) (free : ∀ w ∈ A.set, ¬ S.Collides 𝔭 w) :
    ∀ᶠ T in high A, ∀ l : S ≤ T, T.IsLink (𝔭.comap (down l)) := by
  classical
  obtain ⟨Ω, _, _, x, rfl⟩ := exists_point 𝔭 h𝔭.prime h𝔭.p_mem
  have hF : S.Full := hS.1
  have hU := BaseChange₃.hypU_of_full hF
  obtain ⟨R, _, _, _, _, X, L, cen, hL, u, hu, fin, sp'⟩ := (isJet_link S).exists_point x
  have h' : IsSimple S (Pt.centre X) := cen ▸ h𝔭
  letI : Algebra S.Λ R := RingHom.toAlgebra X
  letI : Algebra S.Λ Ω := x.toAlgebra
  have o : Over S.Λ X := over_self X
  have L0 (μ) : L (X μ) 0 = x μ := by rw [hL]; simp
  have L1 (μ) : L (X μ) 1 = dv x D.K.dε μ := by rw [hL]; rfl
  have dd : IsDir S D.K.dε := dir_dε
  have dε1 : bar D.K.dε (1 : D.K.G) = 0 := by
    have := dd.eq 1 1
    rw [mul_one] at this
    exact left_eq_add.1 this
  have Lg (g : D.K.G) : L (chi X g) = ![chi x g, chi x g * fp Ω (bar D.K.dε g)] := by
    ext i; fin_cases i
    · exact L0 _
    · exact (L1 _).trans (pointDerivative_of x dd.fn g)
  have one : L 1 = ![1, 0] := by
    have := Lg 1
    rw [map_one (chi X), map_one (chi x)] at this
    rw [this, dε1, map_zero, mul_zero]
  have nz (g : D.K.G) : chi x g ≠ 0 := left_ne_zero_of_mul_eq_one (chi_inv x g)
  have Lu (g : D.K.G) : L (u g) = ![1, fp Ω (bar D.K.dε g)] := by
    have := Lg g
    rw [hu, map_smul] at this
    refine smul_right_injective _ (nz g) (this.trans ?_)
    ext i; fin_cases i <;> simp
  obtain ⟨σ, hσ⟩ := exists_σ D.K
  have dual : IsDual L := by
    refine ⟨one, ?_⟩
    have e : L.symm ![0, 1] = u σ - 1 := by
      rw [L.symm_apply_eq, map_sub, Lu, one, hσ, map_one]; ext i; fin_cases i <;> simp
    have e2 : L (u (σ * σ)) = ![1, 2] := by
      rw [Lu, show bar D.K.dε (σ * σ) = 1 + 1 from (dd.eq σ σ).trans (congrArg₂ (· + ·) hσ hσ), map_add, map_one, one_add_one_eq_two]
    have e3 : u (σ * σ) = 1 + L.symm ![0, 1] + L.symm ![0, 1] := L.injective (by
      rw [e2, map_add, map_add, one, L.apply_symm_apply]; ext i; fin_cases i <;> simp [one_add_one_eq_two])
    rw [map_mul, show u σ = 1 + L.symm ![0, 1] by rw [e]; ring] at e3
    linear_combination e3
  have hx : X S.zeta = 0 := by
    apply L.injective
    rw [map_zero]
    ext i; fin_cases i
    · exact (L0 _).trans (RingHom.mem_ker.1 h𝔭.zeta_mem)
    · exact (L1 _).trans ((zetaMul_eq x dd.fn).symm.trans (RingHom.mem_ker.1 h))
  obtain ⟨⟨b, _, hb⟩, c, _, hc⟩ := exists_gens o hx h'
  have s := UnitsAndCharacters.surjective_art_of_hypU hU
  obtain ⟨e, t⟩ := exists_triple o s (fun w m => free_iff.2 (h'.free w m)) hb.1 hc.1
  obtain ⟨⟨k₀, hk₀, uk⟩, m₀, um₀, EU⟩ := t.exists_unit hb.prim hc.prim o s hx h'
  have i0 (a : S.Λ) : L (algebraMap S.Λ R a) 0 = algebraMap S.Λ Ω a := L0 a
  have i1 (a : S.Λ) : ∃ a', L (algebraMap S.Λ R a) 1 = algebraMap S.Λ Ω a' := ⟨mulBy D.K.dε a, (L1 a).trans (mulBy_eq x dd.fn a).symm⟩
  let d0 : D.K.G → Ω := fun g => chi x g - 1
  have hd0 (g : D.K.G) : L (chi X g - 1) 0 = d0 g := by simp [d0, Lg, one]
  have Dp (g : D.K.G) : (chi X g - 1) ^ p = algebraMap Ω R (d0 g ^ p) := by rw [dual.pow_p, hd0]
  have cl := o.cont
  have cM : IsCont S.Λ (corner X b c e) := by
    obtain ⟨_, fb⟩ := t.fst
    obtain ⟨_, fc⟩ := t.snd
    exact ((cl.sub (IsCont.const 1)).pow _).mul ((t.cont.mul (cl.sub (IsCont.const 1))).sub (fb.cont.mul fc.cont))
  have cd : IsCont S.Λ d0 := by
    have := isCont_coord dual i0 i1 (cl.sub (IsCont.const 1)) 0
    simpa only [hd0] using this
  have := Fintype.ofFinite (S.homs (ZMod p))
  let Q : D.K.G → Fin 4 → Ω := fun g => ![L (corner X b c e g) 0 ^ p, L (corner X b c e g) 1 ^ p,
    d0 g ^ (p * p - p) * L (corner X b c e g) 0, d0 g ^ (p * p - p) * L (corner X b c e g) 1]
  let Lf : D.K.G → ((Fin 4 → Ω) × (S.homs (ZMod p) → Ω)) →ₗ[Ω] Ω := fun g =>
    d0 g • ((∑ i, Q g i • (LinearMap.proj i ∘ₗ LinearMap.fst Ω _ _)) +
      d0 g ^ (p * p) • ∑ κ : S.homs (ZMod p), fp Ω (κ.1 g) • (LinearMap.proj κ ∘ₗ LinearMap.snd Ω _ _))
  have Lf_eq (g : D.K.G) (v : Fin 4 → Ω) (y : S.homs (ZMod p) → Ω) :
      Lf g (v, y) = d0 g * (∑ i, Q g i * v i + d0 g ^ (p * p) * ∑ κ : S.homs (ZMod p), fp Ω (κ.1 g) * y κ) := by
    simp [Lf]; ring
  have cQ (i : Fin 4) : IsCont S.Λ fun g => Q g i := by
    have c0 := isCont_coord dual i0 i1 cM 0
    have c1 := isCont_coord dual i0 i1 cM 1
    fin_cases i
    exacts [c0.pow p, c1.pow p, (cd.pow _).mul c0, (cd.pow _).mul c1]
  have pK {z : D.K.G} (hz : ↑z ∈ EisensteinLadder.pKer S) (g : D.K.G) (y) : Lf (g * z) y = Lf g y := by
    obtain ⟨v, y⟩ := y
    have hd : d0 (g * z) = d0 g := by simp [d0, chi_pKer hz]
    have hk (κ : S.homs (ZMod p)) : κ.1 (g * z) = κ.1 g := by
      rw [κ.2.1, κ.2.2 z ((QuotientGroup.eq_one_iff z).1 (EisensteinLadder.toCl_pKer hz)), add_zero]
    simp only [Lf_eq, Q, hd, corner_pKer t hz, hk]
  have cj (g z : D.K.G) (y) : Lf (z * g * z⁻¹) y = Lf g y := by
    obtain ⟨v, y⟩ := y
    have hd : d0 (z * g * z⁻¹) = d0 g := by simp [d0, AuxiliaryPrimeTowers.map_conj]
    have hk (κ : S.homs (ZMod p)) : κ.1 (z * g * z⁻¹) = κ.1 g := by
      have h1 := κ.2.1 (z * g * z⁻¹) z
      rw [inv_mul_cancel_right, κ.2.1 z g] at h1
      linear_combination -h1
    simp only [Lf_eq, Q, hd, corner_conj t, hk]
  have cLf (y) : IsCont S.Λ fun g => Lf g y := by
    obtain ⟨v, y⟩ := y
    simp only [Lf_eq]
    refine cd.mul ((IsCont.sum _ fun i _ => (cQ i).mul (IsCont.const _)).add ((cd.pow _).mul (IsCont.sum _ fun κ _ => ?_)))
    exact (isCont_of_discrete (S.mem_homs_zmod.1 κ.2).2.1 (fun z => fp Ω z)).mul (IsCont.const _)
  have det := far_mem (S := S) (detects_far A) Lf (fun _ => True) fun y g hg _ ne =>
    ⟨{z | Lf z y ≠ 0}, ⟨(cLf y).isOpen_ne _, fun z hz w => by simpa [cj] using hz,
      fun z hz i hi => by
        obtain ⟨_, a, m⟩ := hi
        simpa [pK (EisensteinLadder.inertia_le_pKer a ⟨m, i.2⟩)] using hz, g, ne, hg⟩,
      fun z hz w => by simp only [Set.mem_setOf_eq, pK hz], fun z hz => ⟨trivial, hz⟩⟩
  refine Eventually.filter_mono (high_le (A := A)) ?_
  filter_upwards [det, far_isLevel (A := A), far_ge lev] with T det' ⟨levT, _⟩ _ le
  have new {w : Place p} (i : w ∈ T) (o : w ∉ S) : w ∈ A.set :=
    (levT.mem w i).resolve_left fun m => o (S.isLevel.pPlaces_subset m)
  have sp : Spares S T (RingHom.ker x) := fun w i o => free w (new i o)
  have dle : S.DeepLE T := ⟨le, fun w i o => A.isDeep (new i o) _⟩
  have hT : T.Full := BaseChange₃.full_mono hF dle
  refine isLink_iff.2 ⟨isZero_up h𝔭.1 le sp, (zetaMul_mem_down h𝔭.1 le sp dir_dε).2 h, ?_⟩
  intro a b' c' H
  have fr := free_up h'.1 (T := T) (cen ▸ sp)
  have t' := t.raise le fr
  obtain ⟨θ, Hθ⟩ := t'.exists_theta
  obtain ⟨m₁, um₁, -, EU'⟩ := EU T le (cen ▸ sp)
  simp only [RingHom.comap_ker, RingHom.mem_ker] at H ⊢
  let μ : R := m₁ * m₀
  have hμ : L μ 0 ≠ 0 := fun z => by
    obtain ⟨r, hr⟩ := (um₁.mul um₀).exists_right_inv
    have := dual.mul_zero' μ r
    rw [hr, one, z, zero_mul] at this
    simp at this
  let ya := x (down le a)
  let yb := x (down le b')
  let C : Ω := -x (down le c')
  let l0 : Ω := ya * L μ 0 + yb * L μ 1
  let l1 : Ω := yb * L μ 0
  suffices l0 = 0 ∧ l1 = 0 by
    have hb0 : yb = 0 := (mul_eq_zero.1 this.2).resolve_right hμ
    refine ⟨(mul_eq_zero.1 ?_).resolve_right hμ, hb0⟩
    simpa [l0, hb0] using this.1
  let l : R → Ω := fun r => l0 * L r 0 + l1 * L r 1
  let ψ : R → Ω := fun r => l r ^ p - C ^ (p - 1) * l r
  have hp := (Fact.out : p.Prime)
  have hCp : C ^ (p - 1) * C = C ^ p := pow_sub_one_mul hp.ne_zero C
  have op_add₂ (r r' : R) : l (r + r') = l r + l r' := by simp [l]; ring
  have ψadd (r r' : R) : ψ (r + r') = ψ r + ψ r' := by simp only [ψ, op_add₂, add_pow_char]; ring
  have vanish {a} (ha : a ∈ T.U) (van : ∀ w ∈ S, w ∈ T → Van (T.kummerClass a) w) : ψ (θ a) = 0 := by
    have sT := surj_up s le
    obtain ⟨η, hη, eη⟩ := BaseChange₃.exists_lift hT (UnitsAndCharacters.isKummer_kummerClass sT ha).1 fun w i nd g hg _ =>
      van w (Classical.byContradiction fun o => nd (dle.deep w i o)) i g hg
    have k := EU' η (θ a) (dir_hom hη) ⟨θ, Hθ, a, ha, eη.symm, rfl⟩
    have j (i : Fin 2) : x (down le (T.zetaMul ((![1, D.K.dε] : Fin 2 → _) i * η))) = L (μ * θ a) i := by
      have e : X (down le (T.zetaMul η)) = μ * θ a := by
        rw [show X (down le (T.zetaMul η)) = (X : S.Λ →+* R).comp (down le) (T.zetaMul η) from rfl, zetaMul_eq _ (dir_hom hη).fn, k]
        exact (mul_assoc _ _ _).symm
      rw [← e, hL]
      beta_reduce
      rw [← dv_comp_down x le ((isJet_link S).fn i), dv_zetaMul_eq_zetaMul_mul _ (((isJet_link S).fn i).mono le) (dir_hom hη).fn]
      rfl
    obtain ⟨n, hn⟩ := H η hη
    have j0 := j 0
    have j1 := j 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, one_mul] at j0 j1
    rw [dual.mul_zero'] at j0
    rw [dual.mul_one'] at j1
    have z : l (θ a) = C * n := by
      simp only [map_add, map_mul, map_intCast, RingHom.comp_apply, j0, j1] at hn
      simp only [l, l0, l1, ya, yb, C]
      linear_combination hn
    have np : (n : Ω) ^ p = n := by rw [← map_intCast (fp Ω) n, ← map_pow, ZMod.pow_card]
    simp only [ψ, z, mul_pow, np]
    linear_combination -(n : Ω) * hCp
  letI : Algebra (ZMod p) Ω := (fp Ω).toAlgebra
  obtain ⟨y, hy⟩ : ∃ y : S.homs (ZMod p) → Ω, ∀ w ∈ T, w ∉ S → ∀ g : D.K.G, ↑g ∈ w.D →
      ψ (θ (T.loc w g)) = ∑ κ : S.homs (ZMod p), fp Ω (κ.1 g) * y κ := by
    let I := {q : Place p × D.K.G // q.1 ∈ T ∧ q.1 ∉ S ∧ ↑q.2 ∈ q.1.D}
    obtain ⟨y, hy⟩ := exists_coeff (k := ZMod p) (fun (q : I) (κ : S.homs (ZMod p)) => κ.1 q.1.2)
      (fun q : I => ψ (θ (T.loc q.1.1 q.1.2))) fun ν => by
        obtain ⟨κ, hκ, e1⟩ := extend (S := S) (BaseChange₃.hypU_of_full hT) (G := fun a => ν (ψ (θ a)))
          (fun a a' => by show ν (ψ (θ (a * a'))) = _; rw [UnitsAndCharacters.additiveCharacter_mul Hθ.ch, ψadd, map_add]) fun a ha van => by rw [vanish ha van, map_zero]
        obtain ⟨m1, m2, m3⟩ := T.mem_homs_zmod.1 hκ
        obtain ⟨_, fc⟩ := t.snd
        refine ⟨⟨κ, S.mem_homs_zmod.2 ⟨m1, m2, fun v o g j => (em' (v ∈ T)).elim (m3 v · g j) fun i => ?_⟩⟩, fun q => (e1 _ q.2.1 q.2.2.1 _ q.2.2.2).symm⟩
        obtain ⟨s', k⟩ := Hθ.tame (S := S) i o
        rw [e1 v i o g (v.I_le_D j), (k g (v.I_le_D j)).2, t.unr g ⟨v, o, j⟩, fc.unr g ⟨v, o, j⟩]
        simp [ψ, l, hp.ne_zero]
    exact ⟨y, fun w i o g m => hy ⟨(w, g), i, o, m⟩⟩
  let v : Fin 4 → Ω := ![l0 ^ p, l1 ^ p, -C ^ (p - 1) * l0, -C ^ (p - 1) * l1]
  have lp (r : R) : l r ^ p = l0 ^ p * L r 0 ^ p + l1 ^ p * L r 1 ^ p := by simp only [l, add_pow_char, mul_pow]
  have ppp : d0 = fun g => chi x g - 1 := rfl
  have sumQ (g : D.K.G) : ∑ i, Q g i * v i = l (corner X b c e g) ^ p - C ^ (p - 1) * d0 g ^ (p * p - p) * l (corner X b c e g) := by
    simp [Fin.sum_univ_four, Q, v, lp]
    simp only [l]
    ring
  have dpp (g : D.K.G) : d0 g ^ (p * p - p) * d0 g ^ p = d0 g ^ (p * p) := by
    rw [← pow_add, Nat.sub_add_cancel (Nat.le_mul_self p)]
  have zero := det' (v, -y) fun w hw fw _ => by
    have i : w.place ∈ T := T.mem_primes.1 hw
    have o' : w.place ∉ S := fun m => fw.notMem (S.mem_primes.2 m)
    have dmem := (Gal.isFrob_frob w).mem_D
    have E : corner X b c e (Gal.frob w) = algebraMap Ω R (d0 (Gal.frob w) ^ p) * θ (T.loc w.place (Gal.frob w)) := by
      rw [corner_tame Hθ i o' dmem, Dp]
    have ll (a : Ω) (r : R) : l (algebraMap Ω R a * r) = a * l r := by simp [l, dual.scalar]; ring
    rw [Lf_eq, sumQ, E, ll]
    simp only [Pi.neg_apply, mul_neg, Finset.sum_neg_distrib, ← hy _ i o' _ dmem, ψ, mul_pow, ← pow_mul]
    linear_combination -d0 (Gal.frob w) * C ^ (p - 1) * l (θ (T.loc w.place (Gal.frob w))) * dpp (Gal.frob w)
  obtain ⟨g₀, e₀, n₀⟩ := (plain (exists_deep hF) h𝔭.1).moves
  have n₀' : chi x g₀ ≠ 1 := fun z => n₀ (by rw [RingHom.mem_ker, map_sub, map_one, sub_eq_zero]; exact z)
  have hd : d0 g₀ ≠ 0 := sub_ne_zero.2 n₀'
  have psi0 {k : D.K.G} (hk : k ∈ comm₂ S) : ψ (e k) = 0 := by
    have A1 := zero g₀ e₀ trivial
    have A2 := zero (g₀ * k) (by rw [map_mul, e₀, one_mul]; exact S.has_ε k (comm₂_le hk)) trivial
    have hd' : d0 (g₀ * k) = d0 g₀ := by simp [d0, (chi_clKer x (comm₂_le hk)).1]
    have hκ (κ : S.homs (ZMod p)) : κ.1 (g₀ * k) = κ.1 g₀ := by rw [κ.2.1, κ.2.2 k (comm₂_le hk), add_zero]
    have ll (a : Ω) (r : R) : l (algebraMap Ω R a * r) = a * l r := by simp [l, dual.scalar]; ring
    rw [Lf_eq, sumQ, mul_eq_zero_iff_left hd] at A1
    rw [Lf_eq, sumQ, hd', mul_eq_zero_iff_left hd, corner_comm t hk, Dp, op_add₂, ll, add_pow_char] at A2
    simp only [hκ, mul_pow, ← pow_mul] at A2
    refine (mul_eq_zero.1 (?_ : d0 g₀ ^ (p * p) * ψ (e k) = 0)).resolve_left (pow_ne_zero _ hd)
    simp only [ψ]
    linear_combination A2 - A1 + C ^ (p - 1) * l (e k) * dpp g₀
  have β (g : D.K.G) : L (chi X g + chi X g⁻¹) = ![chi x g + chi x g⁻¹, (chi x g - chi x g⁻¹) * fp Ω (bar D.K.dε g)] := by
    have : bar D.K.dε g⁻¹ = -bar D.K.dε g := by
      have := dd.eq g⁻¹ g
      rw [inv_mul_cancel] at this
      exact eq_neg_of_add_eq_zero_left (this.symm.trans dε1)
    rw [map_add, Lg, Lg, this, map_neg]
    ext i; fin_cases i <;> simp
    ring
  have flat : bar D.K.dε g₀ = 0 := by
    have := D.K.ε_eq g₀
    rw [e₀, Units.val_one, left_eq_add, mul_eq_zero] at this
    rw [bar, this.resolve_left D.K.cast_q_ne_zero, map_zero]
  have lk {k : D.K.G} (hk : k ∈ comm₂ S) : l (e k) = 0 := by
    obtain ⟨k', hk', ek⟩ := t.scale g₀ hk
    have el : l (e k') = (chi x g₀ + chi x g₀⁻¹) * l (e k) := by
      simp [ek, l, dual.mul, β, flat]; ring
    have A1 := psi0 hk
    have A2 := psi0 hk'
    simp only [ψ, el, mul_pow] at A1 A2
    have ne := AuxiliaryPrimeTowers.trace_ne (p := p) n₀' 1 one_pos
    rw [pow_one] at ne
    refine pow_eq_zero_iff hp.ne_zero |>.1 ((mul_eq_zero.1 (?_ : ((chi x g₀ + chi x g₀⁻¹) ^ p - (chi x g₀ + chi x g₀⁻¹)) * l (e k) ^ p = 0)).resolve_left (sub_ne_zero.2 ne))
    linear_combination A2 - (chi x g₀ + chi x g₀⁻¹) * A1
  obtain ⟨g₁, hg₁⟩ : ∃ g, (chi x g - chi x g⁻¹) * fp Ω (bar D.K.dε g) ≠ 0 := by
    by_contra! z
    have sq (g : D.K.G) (hg : bar D.K.dε g = 1) : chi x g * chi x g = 1 := by
      have := z g
      rw [hg, map_one, mul_one, sub_eq_zero] at this
      exact (congrArg (chi x g * ·) this).trans (chi_inv x g)
    have h1 := sq σ hσ
    have h2 := sq (σ * g₀) ((dd.eq σ g₀).trans (by rw [show PadicInt.toZMod (D.K.dε g₀) = 0 from flat, add_zero]; exact hσ))
    rw [map_mul] at h2
    exact n₀' (chi_eq_one_of_pow (m := 2) two_ne_zero (by linear_combination h2 - chi x g₀ * chi x g₀ * h1))
  obtain ⟨k₁, hk₁, ek₁⟩ := t.scale g₁ hk₀
  have z0 := lk hk₀
  have z1 := lk hk₁
  have r0 : L (e k₀) 0 ≠ 0 := fun z => by
    obtain ⟨r, hr⟩ := uk.exists_right_inv
    have := dual.mul_zero' (e k₀) r
    rw [hr, one, z, zero_mul] at this
    simp at this
  simp [ek₁, l, dual.mul, β] at z1
  simp only [l] at z0
  rw [show chi x g₁⁻¹ = (chi x g₁)⁻¹ by simp] at hg₁
  have l1z : l1 = 0 := (mul_eq_zero.1 (show l1 * ((chi x g₁ - (chi x g₁)⁻¹) * fp Ω (bar D.K.dε g₁) * L (e k₀) 0) = 0 by
    linear_combination z1 - (chi x g₁ + (chi x g₁)⁻¹) * z0)).resolve_right (mul_ne_zero hg₁ r0)
  refine ⟨(mul_eq_zero.1 ?_).resolve_right r0, l1z⟩
  simpa [l1z] using z0

end ArtinAllFieldsProofs.ClassCombinationCoefficients
