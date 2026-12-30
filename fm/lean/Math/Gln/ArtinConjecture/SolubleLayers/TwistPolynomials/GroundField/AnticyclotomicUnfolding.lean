import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.Representations
import Gln.ArtinConjecture.SolubleLayers.TwistPolynomials.Dominance.AdditiveCharacters
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Divisibility.IdealsAndMinors
namespace ArtinSoluble.G.Base
open R Iwasawa IsLocalRing Expansion System

variable {p : ℕ} [Fact p.Prime] {D : Setting p} (C : Ctx D) {σ G : Type} [Fintype σ] {z : σ → Place p} {c : σ → σ} {F Q T W : Set (Place p)}

theorem exists_add (n : Norm D z c) (o : Aux.Onto D.K ℤ_[p] F Q) (hF : ∀ i, z i ∈ F) (hT : IsCStablePrimeSet D D.K T) (hW : D.CStable W)
    (zT : ∀ i, (z i).prime D.K ∪ Q ⊆ T) (zW : ∀ i, W ⊆ F \ (z i).prime D.K) (x y : σ → ℤ) :
    ∃ a, CharacterDominance.Kind D D.K True T W a ∧ ∀ i, a (C.τ (z i)) = (x i + x (c i) : ℤ) ∧ a (C.φ (z i)) = (y i - y (c i) : ℤ) := by
  have dp := fun i => C.isDeep (n.line i)
  have mτ : ∀ i, C.τ (z i) ∈ (z i).D ⊓ D.K := fun i => ⟨(z i).I_le_D (dp i).isTau.1.1, (dp i).isTau.1.2⟩
  have mφ : ∀ i, C.φ (z i) ∈ (z i).D ⊓ D.K := fun i => ⟨(dp i).isFrob.mem_D, (dp i).isFrob.mem⟩
  choose f fτ fφ _ using fun i => (dp i).exists_coords
  let l : σ → Multiplicative (ℤ_[p] × ℤ_[p]) →ₜ* Multiplicative ℤ_[p] := fun i =>
    ⟨.mk' (fun t => .ofAdd (x i * t.toAdd.1 + y i * t.toAdd.2)) fun _ _ => by rw [← ofAdd_add]; congr 1; simp; ring,
      show Continuous fun t : ℤ_[p] × ℤ_[p] => x i * t.1 + y i * t.2 by fun_prop⟩
  choose a ha e using fun i => CharacterDominance.extend o (hF i) ((l i).comp (f i))
  have k : CharacterDominance.IsAdd D.K T W (∑ i, a i) := (CharacterDominance.add D.K T W).sum_mem fun i _ => (ha i).mono (zT i) (zW i)
  have v : ∀ i g (hg : g ∈ (z i).D ⊓ D.K), (∑ i, a i) g = x i * (f i ⟨g, hg⟩).toAdd.1 + y i * (f i ⟨g, hg⟩).toAdd.2 := fun i g hg => by
    rw [Finset.sum_apply, Fintype.sum_eq_single i fun j hj => (ha j).triv _ ⟨hF i, fun h => hj (n.distinct _ _ h)⟩ g hg.1 hg.2]
    exact e i g hg
  generalize ∑ i, a i = b at k v
  have vτ : ∀ i, b (C.τ (z i)) = x i := fun i => by rw [v i _ (mτ i), fτ i _ rfl]; simp
  have vφ : ∀ i, b (C.φ (z i)) = y i := fun i => by rw [v i _ (mφ i), fφ i _ rfl]; simp
  refine ⟨_, k.minus (isFld_K D) hT hW True, fun i => ?_⟩
  obtain ⟨g, hg, h⟩ := n.lines.conj i
  rw [← C.φ_smul (n.line i) _ D.conjugation_mem_conjugationFixedField, show D.c * C.τ (z i) * D.c⁻¹ = (C.τ (D.c • z i))⁻¹ by simp [C.τ_c (n.line i), mul_assoc], ← h,
    C.φ_smul (n.line _) g (D.setting_le_conjugationFixedField hg), C.τ_smul (n.line _) g hg, k.inv (D.conj_mem_K (D.K_le_F hg) (mτ _).2), k.conj hg (mτ _).2, k.conj hg (mφ _).2]
  simp [vτ, vφ]

set_option synthInstance.maxHeartbeats 200000 in
set_option maxHeartbeats 800000 in
theorem exists_twisted [DecidableEq σ] [CommGroup G] [TopologicalSpace G] [IsFiniteZpModule p G] (f : Iwasawa C.X.Λ G →ₐ[C.X.Λ] C.O)
    (hf : ∃ R, C.Small R ∧ ∀ x, f x ∈ R) (a : G →* σ → Multiplicative ℤ_[p]) :
    ∃ (f' : Iwasawa C.X.Λ G →ₐ[C.X.Λ] C.O) (u : (σ → Multiplicative ℤ_[p]) →* C.Oˣ), (∃ R, C.Small R ∧ ∀ x, f' x ∈ R) ∧
      (∀ g, f' (of _ g) = f (of _ g) * u (a g)) ∧ ∀ d : σ, ∃ F : Iwasawa C.X.Λ G →+* PowerSeries C.κ,
        (∀ r, F r ≠ 0 → IsUnit (f' r)) ∧ (∀ r, (F r).constantCoeff = C.red (f r)) ∧
        (∀ l, F (algebraMap C.X.Λ _ l) = .C (C.red (f (algebraMap C.X.Λ _ l)))) ∧ (∀ g, a g = 1 → F (of _ g) = .C (C.red (f (of _ g)))) ∧
        ∀ g (n : σ → ℤ), (∀ i, a g i = .ofAdd (n i : ℤ_[p])) → (F (of _ g)).coeff 1 = C.red (f (of _ g)) * n d := by
  obtain ⟨R, s, m⟩ := hf
  have := C.cnl s
  obtain ⟨f, rfl⟩ : ∃ f₀ : Iwasawa C.X.Λ G →ₐ[C.X.Λ] R, R.val.comp f₀ = f := ⟨f.codRestrict R m, rfl⟩
  have ex : ∀ i : σ, ∃ u : Multiplicative ℤ_[p] →* MvPowerSeries σ R, (∀ t, (u t).constantCoeff = 1) ∧ u (.ofAdd 1) = 1 + .X i := fun i => by
    obtain ⟨F, F0, -, F1⟩ := exists_deformation (p := p) (A := C.X.Λ) (g := fun _ : Unit => Multiplicative.ofAdd (1 : ℤ_[p])) (fun _ => ⟨.id _, rfl, by simp⟩)
      (f.comp (push C.X.Λ (1 : _ →ₜ* G))).toRingHom (fun _ => .X i) (by simp)
    exact ⟨F.toMonoidHom.comp (of _), fun t => by simp [F0], by simpa using F1 ()⟩
  choose v v0 v1 using ex
  obtain ⟨u, hu⟩ : ∃ u : (σ → Multiplicative ℤ_[p]) →* MvPowerSeries σ R, ∀ t, u t = ∏ i, v i (t i) := ⟨∏ i, (v i).comp (Pi.evalMonoidHom _ i), by simp⟩
  have u0 : ∀ t, (u t).constantCoeff = 1 := by simp [hu, v0]
  obtain ⟨F, FA, FG⟩ := Iwasawa.exists_ringHom (p := p) (G := G) ((MvPowerSeries.C (σ := σ)).comp (algebraMap C.X.Λ R)) (maximalIdeal _)
    (fun h => Char.p_nonunit s (by simpa using h.map MvPowerSeries.constantCoeff))
    (((MvPowerSeries.C (σ := σ)).comp f.toRingHom).toMonoidHom.comp (of _) * u.comp a)
    fun g h => Char.of_sub_one s f g (by simpa [u0] using h.map MvPowerSeries.constantCoeff)
  replace FG : ∀ g, F (of _ g) = .C (f (of _ g)) * u (a g) := FG
  have F0 : ∀ r, f r = (F r).constantCoeff := RingHom.congr_fun (ringHom_ext' (p := p) (maximalIdeal R) (F := f.toRingHom)
    (F' := MvPowerSeries.constantCoeff.comp F) (Char.p_nonunit s) (Char.of_sub_one s f) (by simp [FA]) (by simp [FG, u0]))
  obtain ⟨j, jC, ⟨R', s', m'⟩, jd⟩ := C.gauss s σ
  refine ⟨⟨j.comp F, fun l => by simp [FA, jC]⟩, (j.toMonoidHom.comp u).toHomUnits, ⟨R', s', fun _ => m' _⟩, fun g => by simp [FG, jC], fun d => ?_⟩
  obtain ⟨t, t0, tC, tX⟩ : ∃ t : MvPowerSeries σ C.κ →+* PowerSeries C.κ, (∀ x, (t x).constantCoeff = x.constantCoeff) ∧
      (∀ x, t (.C x) = .C x) ∧ ∀ i, t (.X i) = if i = d then .X else 0 := by
    obtain ⟨t, h1, h2, h3⟩ := exists_subst (fun i : σ => if i = d then (.X () : MvPowerSeries Unit C.κ) else 0) (fun i => by split_ifs <;> simp)
    refine ⟨t, ?_, ?_, ?_⟩ <;> assumption
  let q := t.comp (MvPowerSeries.map (C.red.comp R.val.toRingHom))
  refine ⟨q.comp F, fun r h => by_contra fun n => h ?_, fun r => by simp [q, t0, F0], by simp [q, FA, tC], fun g h => by simp [q, FG, h, tC], fun g n h => ?_⟩
  · refine (congrArg t (MvPowerSeries.ext fun k => by_contra fun e => ?_)).trans t.map_zero
    exact n (isUnit_of_dvd_unit ((jd _ (F r)).mp dvd_rfl k) ((C.isUnit_iff _).mpr e))
  let δ : (σ → Multiplicative ℤ_[p]) →* Multiplicative C.κ := .mk' (fun x => .ofAdd ((q (u x)).coeff 1)) fun x y => by
    simp [PowerSeries.coeff_one_mul, q, t0, u0]
  have h1 : ∀ i, (δ (Pi.mulSingle i (.ofAdd 1))).toAdd = if i = d then 1 else 0 := fun i => by
    change (q (u _)).coeff 1 = _
    rw [hu, Fintype.prod_eq_single i (by simp +contextual)]
    simp [v1, q, tX, apply_ite (PowerSeries.coeff 1)]
  have : (δ (a g)).toAdd = n d := by
    rw [← Finset.univ_prod_mulSingle (a g)]
    simp only [h, ← zsmul_one (R := ℤ_[p]), ofAdd_zsmul, Pi.mulSingle_zpow, map_prod, map_zpow, toAdd_prod, toAdd_zpow, h1]
    simp
  rw [← this]
  simp [δ, q, FG, tC]

variable {C}

theorem Pt.η_eq_one (P : Pt C) (hT : P.S ⊆ T) {g : D.GK} (h : toTor D.K.toSubgroup D.c T g = 1) : (P.η g : C.κ) = 1 := by
  have : IsOfFinOrder (toCl _ P.S (g / D.cK g)) := by
    by_contra n
    obtain ⟨a, ha⟩ := Divides.exists_form (p := p) n
    have k : CharacterDominance.IsAdd D.K P.S ∅ fun x => (a (cl D.K.toSubgroup P.S x)).toAdd :=
      ⟨fun x hx y hy => by simp [cl_mul hx hy], by simp only [cl_coe]; exact (a.comp (toCl _ P.S)).continuous,
        fun v hv x hx _ => by simp [cl_eq_one_of_mem_I hv hx], nofun⟩
    replace k := k.minus (isFld_K D) ⟨P.level.toIsPrimeSet, P.cStable⟩ nofun True
    have := toTor_eq_one.mp h _ ⟨k.cont, fun x y => k.mul x x.2 y y.2, fun v hv x hx => k.unr v (hv <| hT ·) x hx x.2,
      fun x y e => by rw [e]; exact k.anti trivial x x.2⟩
    rw [← D.coe_conj_complexConjugation, cl_coe, cl_coe, ← toAdd_div, ← map_div, ← map_div] at this
    exact ha this
  obtain ⟨n, hn, e⟩ := this.exists_pow_eq_one
  obtain ⟨R, s, m⟩ := P.twist.isChar.oneUnit g g.2
  refine Char.eq_one_of_pow (h := s) (n := 2 * n) (by omega) ⟨P.χ g, m, rfl⟩ ?_
  have := P.alg_of ((g / D.cK g) ^ n)
  rw [map_pow, e] at this
  simpa [P.η_c, pow_mul, pow_two] using this.symm

end ArtinSoluble.G.Base
