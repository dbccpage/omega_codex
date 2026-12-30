import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Words.Dense
import Gln.ArtinConjecture.AllFields.CharacterSpaces.InductionStep
noncomputable section
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.CA IsLocalRing
variable (p : ℕ) [Fact p.Prime] (V : Type) (N : ℕ)

abbrev Entries : Type := MvPowerSeries (V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2}) ℤ_[p]

variable {V}
def genTri (v : V) (a : Fin 3) : Matrix (Fin N) (Fin N) (Entries p V N) :=
  1 + .of fun i k => if h : i ≤ k then .X (v, a, ⟨(i, k), h⟩) else 0

variable {p N} [Finite V] {B : Type} [CommRing B] [IsCNL B] [IsDomain B] [Algebra (Entries p V N) B]

open TriangularWords MvPowerSeries in
theorem TriangularWords.eq_zero {f : Entries p V N} (h : ∀ I : Ideal (Entries p V N),
    (∀ v : V, ∃ w ∈ Submonoid.closure {genTri p N v 1, genTri p N v 2}, ∀ i k, genTri p N v 0 i k - w i k ∈ I) → f ∈ I) : f = 0 := by
  classical
  obtain ⟨ψ, ψC, ψX⟩ := exists_hom (R := ℤ_[p]) (S := MvPowerSeries (WordIndex₂ V N) (Entries p V N)) (C.comp C)
    (fun i : V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2} => if i.2.1 = 0 then X (i.1, i.2.2) else C (X i)) fun i => by split_ifs; exacts [X_mem _, mem_max.2 (by rw [constantCoeff_C]; exact X_mem _)]
  suffices z : ψ f = 0 by
    obtain ⟨χ, χC, χX⟩ := exists_hom (.id (Entries p V N)) (fun e : WordIndex₂ V N => X (e.1, 0, e.2)) fun _ => X_mem _
    simpa [z] using RingHom.congr_fun (Iwasawa.Adic.series_ext (maximalIdeal _) (F := .id _) (F' := χ.comp ψ) X_mem (by simp [← c_eq_algebraMap, ψC, χC])
      fun ⟨v, a, e⟩ => by by_cases h : a = 0 <;> simp [ψX, χC, χX, h]) f
  let Γ := Submonoid.pi .univ fun v : V => .closure {genTri p N v 1, genTri p N v 2}
  have ind {w} (hw : w ∈ Γ) (v) (M : Submonoid _) (h : ∀ a ≠ 0, genTri p N v a ∈ M) : w v ∈ M :=
    Submonoid.closure_le.2 (Set.pair_subset (h 1 (by decide)) (h 2 (by decide))) (hw v trivial)
  have gen {S : Type} [CommRing S] (g : Entries p V N →+* S) (v a i k) :
      g (genTri p N v a i k) = (1 : Matrix _ _ S) i k + if h : i ≤ k then g (X (v, a, ⟨(i, k), h⟩)) else 0 := by simp [genTri, Matrix.one_apply, apply_dite g]
  have small {S : Type} [CommRing S] [IsLocalRing S] (g : Entries p V N →+* S) (hg : ∀ i, g (X i) ∈ maximalIdeal S) {w} (hw : w ∈ Γ) (e) : g (co w e) ∈ maximalIdeal S := by
    have : mp ((residue S).comp g) w = 1 := funext fun v => ind hw v (MonoidHom.mker ((residue S).comp g).mapMatrix) fun a _ =>
      Matrix.ext fun i k => (gen ((residue S).comp g) v a i k).trans (by simp [(residue_eq_zero_iff _).2 (hg _)])
    exact (residue_eq_zero_iff _).1 ((congrFun (co_mp ((residue S).comp g) w) e).symm.trans (by rw [this]; simp [co]))
  have van {w} (hw : w ∈ Γ) : Van (ψ f) (co w) := by
    refine ⟨small (.id _) X_mem hw, fun φ hC hX => h (RingHom.ker (φ.comp ψ)) fun v => ⟨w v, hw v trivial, fun i k => (RingHom.sub_mem_ker_iff _).2 ?_⟩⟩
    have fix := ind hw v (RingHom.eqLocus ((φ.comp ψ).mapMatrix (m := Fin N)) (RingHom.id _)).toSubmonoid fun a ha =>
      Matrix.ext fun i k => (gen (φ.comp ψ) v a i k).trans (by change _ = genTri p N v a i k; simp [ψX, ha, hC, genTri])
    change (w v).map (φ.comp ψ) = w v at fix
    have tri : (w v).BlockTriangular id := ind hw v ⟨⟨{m | m.BlockTriangular id}, .mul⟩, Matrix.blockTriangular_one⟩ fun a _ =>
      Matrix.blockTriangular_one.add fun i k h => dif_neg (not_le.2 h)
    refine (gen _ v 0 i k).trans (Eq.trans ?_ (congrFun₂ fix i k).symm)
    split_ifs with le
    · simp [ψX, hX, co]
    · simp [tri (not_le.1 le), (not_le.1 le).ne']
  obtain ⟨π, hπ, π0⟩ : ∃ π ∈ maximalIdeal (MvPowerSeries (WordIndex₂ V N) (ZMod p)), WordIndex₂ V N → π ≠ 0 := by
    obtain _ | ⟨⟨i⟩⟩ := isEmpty_or_nonempty (WordIndex₂ V N)
    exacts [⟨0, zero_mem _, isEmptyElim⟩, ⟨X i, X_mem i, fun _ h => by simpa using congrArg (coeff (.single i 1)) h⟩]
  have sm (i : V × Fin 3 × {e : Fin N × Fin N // e.1 ≤ e.2}) :
      (if i.2.2.1.1 = i.2.2.1.2 then if i.2.1 = 1 then X (i.1, i.2.2) else 0 else if i.2.1 = 1 then 0 else π) ∈ maximalIdeal _ := by
    split_ifs; exacts [X_mem _, zero_mem _, zero_mem _, hπ]
  obtain ⟨g, -, gX⟩ := exists_hom (C.comp (PadicInt.toZMod (p := p))) _ sm
  have : IsDomain (Entries p V N) := NoZeroDivisors.to_isDomain _
  have : IsDomain (MvPowerSeries (WordIndex₂ V N) (ZMod p)) := NoZeroDivisors.to_isDomain _
  have : CharP (MvPowerSeries (WordIndex₂ V N) (ZMod p)) p := charP_of_injective_ringHom C.injective p
  by_contra n
  obtain ⟨f', f0, hf⟩ := descend g n
  have mem (v : V) (a : Fin 3) (ha : a = 1 ∨ a = 2) {m : Matrix (Fin N) (Fin N) _} (h : ∀ i k, g (genTri p N v a i k) = m i k) : Pi.mulSingle (M := fun _ => Matrix (Fin N) (Fin N) _) v m ∈ Γ.map (mp g) :=
    ⟨Pi.mulSingle v (genTri p N v a), (Submonoid.mulSingle_mem_pi ..).2 fun _ => Submonoid.subset_closure (ha.imp (congrArg _) (congrArg _)), (mp_single ..).trans (congrArg _ (Matrix.ext h))⟩
  refine f0 (dense p X_mem (kronecker (Nat.Prime.one_lt Fact.out)) hπ π0 (Γ.map (mp g)) (fun v => mem v 1 (.inl rfl) fun i k => ?_) (fun v => mem v 2 (.inr rfl) fun i k => ?_) ?_)
  · by_cases h : i = k <;> simp [gen, gX, h]
  · by_cases h : i = k <;> simp [gen, gX, h, uni, lt_iff_le_and_ne]
  · rintro _ ⟨w, hw, rfl⟩; rw [co_mp]; exact hf _ (van hw) (small g (fun i => gX i ▸ sm i) hw)

theorem eq_zero_of_words (𝔶 : Ideal B) [𝔶.IsPrime] (le : maximalIdeal (Entries p V N) ≤ 𝔶.comap (algebraMap _ B))
    (flat : Module.Flat (Entries p V N) (Localization.AtPrime 𝔶)) {b : B}
    (h : ∀ (𝔞 : Ideal B) (e : ℕ), maximalIdeal B ^ e ≤ 𝔞 →
      (∀ v : V, let x a := (genTri p N v a).map (algebraMap _ (B ⧸ 𝔞)); x 0 ∈ Submonoid.closure {x 1, x 2}) → b ∈ 𝔞) : b = 0 := by
  let C := Localization.AtPrime 𝔶
  have thin (I : Ideal (Entries p V N)) (hI : ∀ v : V, ∃ w ∈ Submonoid.closure {genTri p N v 1, genTri p N v 2}, ∀ i k, genTri p N v 0 i k - w i k ∈ I) :
      algebraMap B C b ∈ I.map (algebraMap _ C) := by
    rw [IsScalarTower.algebraMap_eq (Entries p V N) B C, ← Ideal.map_map]
    refine Ideal.mem_map_of_mem _ (Ideal.Quotient.eq_zero_iff_mem.1 (IsHausdorff.haus' (I := maximalIdeal B) _ fun e => ?_))
    rw [SModEq.zero, Ideal.smul_top_eq_map]
    refine Ideal.mem_quotient_iff_mem_sup.2 (h _ e le_sup_left fun v => ?_)
    obtain ⟨w, hw, hI⟩ := hI v
    have := Submonoid.mem_map_of_mem (algebraMap (Entries p V N) (B ⧸ maximalIdeal B ^ e ⊔ I.map (algebraMap _ B))).mapMatrix hw
    rw [MonoidHom.map_mclosure, Set.image_pair] at this
    exact Set.mem_of_eq_of_mem (Matrix.ext fun i k => Ideal.Quotient.eq.2 (Ideal.mem_sup_right (by simpa using Ideal.mem_map_of_mem (algebraMap _ B) (hI i k)))) this
  refine IsLocalization.injective C 𝔶.primeCompl_le_nonZeroDivisors (Eq.trans ?_ (map_zero _).symm)
  refine (Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal C) Ideal.IsPrime.ne_top').le (Ideal.mem_iInf.2 fun n => ?_)
  obtain ⟨I, hI⟩ := chevalley (fun I : {I : Ideal (Entries p V N) // algebraMap B C b ∈ I.map (algebraMap _ C)} => I.1)
    (fun I J => ⟨⟨_, Common.mem_map_inf I.2 J.2⟩, inf_le_left, inf_le_right⟩) (eq_bot_iff.2 fun f hf => TriangularWords.eq_zero fun I hI => Ideal.mem_iInf.1 hf ⟨I, thin I hI⟩) n
  exact Ideal.pow_right_mono (Ideal.map_le_iff_le_comap.2 fun x hx => by exact (IsLocalization.AtPrime.to_map_mem_maximal_iff C 𝔶 _).2 (le hx)) n ((Ideal.map_pow ..).le (Ideal.map_mono hI I.2))

end ArtinAllFields.EF.MC
