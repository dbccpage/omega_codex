import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.DualCocycleLocal
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.Smoothness
import Gln.ArtinConjecture.AllFieldsProofs.Selmer.DualSelmerObstruction.UnramifiedAtTamePrime
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
open ArtinAllFields ArtinAllFields.EF ArtinAllFields.EF.EveryFieldAutomorphy ArtinSoluble ArtinSoluble.L ArtinAllFields.Gal IsLocalRing ArtinSoluble.DiscreteCohomology ArtinSoluble.Dual ArtinAllFieldsProofs.SquareZeroLiftDefects ArtinAllFieldsProofs.TraceZeroAdjointModule
open ArtinAllFields.EF.RankInduction₂ (WildPrime TamePrime far)
variable {p : ℕ} [Fact p.Prime]

theorem toZMod_locConst : IsLocallyConstant (PadicInt.toZMod : ℤ_[p] → ZMod p) := by
  rw [IsLocallyConstant.iff_eventually_eq]
  intro x
  filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy
  have hm : y - x ∈ RingHom.ker (PadicInt.toZMod : ℤ_[p] →+* ZMod p) := by
    rw [PadicInt.ker_toZMod, IsLocalRing.mem_maximalIdeal, PadicInt.mem_nonunits, ← dist_eq_norm]
    exact hy
  have := RingHom.mem_ker.1 hm
  rwa [map_sub, sub_eq_zero] at this

theorem tame_tau_one {E₁ : ImagQuad p} {F : Fld E₁} (v : TamePrime F) (hI : v.1.place.I ≤ F.G) :
    v.1.place.tame (tau v.1 : 𝔾 p) = 1 := by
  have hex : ∃ g : F.G, Place.IsTau F.G v.1.place ↑g ∧ (v.1.place.I ≤ F.G → v.1.place.tame ↑g = 1) := by
    obtain ⟨τ, hτ, h1⟩ := Place.tame_surjOn (w := v.1.place) v.2 1
    exact ⟨⟨τ, hI hτ⟩, ⟨⟨hτ, hI hτ⟩, fun σ _ => by rw [h1]; exact one_dvd _⟩, fun _ => h1⟩
  unfold tau
  exact (Classical.epsilon_spec hex).2 hI

theorem frob_isFrob_f {E₁ : ImagQuad p} {F : Fld E₁} (v : F.Prime) : Place.IsFrob F.G v.place (frob v : 𝔾 p) := by
  have hex : ∃ g : F.G, Place.IsFrob F.G v.place ↑g := by
    obtain ⟨φ, hφ⟩ := Place.exists_isFrob F.K v.place
    exact ⟨⟨φ, hφ.1⟩, hφ⟩
  unfold frob
  exact Classical.epsilon_spec hex

theorem frob_new {n : ℕ} {R : Type} [CommRing R] [IsLocalRing R] {D : Setting p} {A : D.Cls} (S₀ : A.Level)
    {S : D.K.Lev} (hS : S₀.1 ≤ S) (hSA : D.IsLevel A.set S)
    (hN : ¬ p ∣ n + 1) [Finite R] (hp : (p : R) = 0)
    (P : Sol D.K n R) (hP : IsSol S P) (hη : ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → P.η v = 0)
    (y : D.K.G → M0D p n R) (hy : y ∈ Z1S (dualTraceZeroAdjointRep p hP.rep) S.set)
    (ho : ∀ i : LevelPrime S, ∀ X ∈ SelmerLocalCondition₂ P hP.rep i, pair (pl i) (evB p n R) X y = 0) :
    ∀ v : TamePrime D.K, v.1 ∈ S.primes → v.1 ∉ S₀.1.primes → ∀ r : R,
      y (frob v.1) (pr (unit_of hp hN) (r • P.x (frob v.1))) = 0 := by
  intro v hv hv0 r
  have hU := unit_of hp hN
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have hz : ∀ N : M0 0 R, N = 0 := fun N => Subtype.ext (by
      ext i j
      have h := mem_M0.1 N.2
      fin_cases i; fin_cases j
      simpa [Matrix.trace, Fin.sum_univ_one] using h)
    rw [hz (pr _ _), map_zero]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hdeep, hDK⟩ := deep_tame hSA v hv
  have hI : v.1.place.I ≤ D.K.G := (Place.I_le_D _).trans hDK
  have hvS : v.1.place ∈ S.set := (Fld.Lev.mem_primes S).1 hv
  have hvS0 : v.1.place ∉ S₀.1.set := fun h => hv0 ((Fld.Lev.mem_primes S₀.1).2 h)
  have hη0 : P.η v = 0 := hη v hv hv0
  have h1 := x_one hP.rep
  have hxτ : P.x (tau v.1) = 1 := x_tau_one hP v hη0
  have hxτi : P.x (tau v.1)⁻¹ = 1 := by
    have := hP.rep.mul (tau v.1)⁻¹ (tau v.1)
    rw [inv_mul_cancel, h1, hxτ, Matrix.mul_one] at this; exact this.symm
  have heps : ∀ g : D.K.G, (g : 𝔾 p) ∈ v.1.place.D → eps p (g : 𝔾 p) = 1 := fun g hg =>
    MonoidHom.mem_ker.1 (hdeep.2 ⟨hg, g.2⟩)
  have ht1 : v.1.place.tame 1 = 0 := by
    have := Place.tame_mul v.1.place 1 1
    simpa using this
  have hLC : IsLocallyConstant fun g : D.K.G => (P.x g, PadicInt.toZMod (v.1.place.tame (g : 𝔾 p))) :=
    (locConst_of_isCont hP.rep.cont).comp₂
      ((toZMod_locConst.comp_continuous (Place.continuous_tame _)).comp_continuous continuous_subtype_val) Prod.mk
  obtain ⟨U, hUU⟩ := smoothOn_of_locConst (K := D.K.K) (H := ⊤) isClosed_univ
    (fun g : D.K.G => (P.x g, PadicInt.toZMod (v.1.place.tame (g : 𝔾 p)))) (hLC.comp_continuous continuous_subtype_val)
  have hUx : ∀ u : D.K.G, (u : 𝔾 p) ∈ U → P.x u = 1 ∧ PadicInt.toZMod (v.1.place.tame (u : 𝔾 p)) = 0 := by
    intro u hu
    have := hUU 1 u trivial trivial hu
    simp only [one_mul, Prod.mk.injEq] at this
    refine ⟨this.1.trans h1, this.2.trans ?_⟩
    show PadicInt.toZMod (v.1.place.tame 1) = 0
    rw [ht1, map_zero]
  have hφ := frob_isFrob_f v.1
  have hcomm : ∀ a : D.K.G, (a : 𝔾 p) ∈ v.1.place.D → P.x a * P.x (frob v.1) = P.x (frob v.1) * P.x a := by
    intro a ha
    obtain ⟨k, ν, u, hν, hu, huU, rfl⟩ :=
      frob_decomp (K := D.K.G) (H := v.1.place.D) (L := D.K.K) (w := v.1.place) (φ := frob v.1) (by rw [inf_comm]) hφ U a ha
    have hxν : P.x ν = 1 := x_unram_new S₀ hSA P hP hη v hv hv0 ν hν.2
    have hxu : P.x u = 1 := (hUx u huU).1
    rw [hP.rep.mul, hP.rep.mul, hxν, hxu, Matrix.mul_one, Matrix.mul_one, ← hP.rep.mul, ← hP.rep.mul]
    congr 1
    first
      | exact pow_mul_comm' _ _
      | exact ((Commute.refl (frob v.1)).zpow_left _).eq
  set N := pr hU (r • P.x (frob v.1)) with hNdef
  have hNval : N.1 = r • P.x (frob v.1) - ((↑hU.unit⁻¹ : R) * (r • P.x (frob v.1)).trace) • (1 : Mat (m + 1) R) := rfl
  have hρN : ∀ a : D.K.G, (a : 𝔾 p) ∈ v.1.place.D → traceZeroAdjointRep hP.rep a N = N := by
    intro a ha
    apply Subtype.ext
    have hinv : P.x a * P.x a⁻¹ = 1 := by rw [← hP.rep.mul, mul_inv_cancel, h1]
    have hc : P.x a * N.1 = N.1 * P.x a := by
      rw [hNval, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, hcomm a ha, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, Matrix.one_mul]
    show P.x a * N.1 * P.x a⁻¹ = N.1
    rw [hc, Matrix.mul_assoc, hinv, Matrix.mul_one]
  have : CharP R p := (CharP.charP_iff_prime_eq_zero (Fact.out : p.Prime)).2 hp
  let ι : ZMod p →+* R := ZMod.castHom (dvd_refl p) R
  let t : D.K.G → R := fun g => ι (PadicInt.toZMod (v.1.place.tame (g : 𝔾 p)))
  let X : D.K.G → M0 (m + 1) R := fun g => smulHom (t g) N
  have htadd : ∀ a b : D.K.G, (a : 𝔾 p) ∈ v.1.place.D → t (a * b) = t a + t b := by
    intro a b ha
    simp only [t]
    rw [Subgroup.coe_mul, Place.tame_mul, heps a ha, Units.val_one, one_mul, map_add, map_add]
  have hsm_add : ∀ s s' : R, smulHom s N + smulHom s' N = smulHom (s + s') N := fun s s' =>
    Subtype.ext (by simp [smulHom, add_smul])
  have hXZ : X ∈ Z1 (traceZeroAdjointRep hP.rep) v.1.place.D := by
    refine ⟨⟨U, fun a u ha hu huU => ?_⟩, fun a b ha hb => ?_⟩
    · have hu0 : t u = 0 := by simp only [t]; rw [(hUx u huU).2, map_zero]
      show smulHom (t (a * u)) N = smulHom (t a) N
      rw [htadd a u ha, hu0, add_zero]
    · show smulHom (t (a * b)) N = smulHom (t a) N + traceZeroAdjointRep hP.rep a (smulHom (t b) N)
      rw [← smul_comm_rho, hρN a ha, hsm_add, htadd a b ha]
  have htτ : t (tau v.1) = 1 := by
    simp only [t]; rw [tame_tau_one v hI, map_one, map_one]
  have hXτ : X (tau v.1) = N := by
    show smulHom (t (tau v.1)) N = N
    rw [htτ]; exact Subtype.ext (by simp [smulHom])
  have hXL : X ∈ SelmerLocalCondition₂ P hP.rep ⟨v.1, hv⟩ := by
    unfold SelmerLocalCondition₂
    rw [dif_neg v.2]
    refine ⟨hXZ, fun j => if j.val ≤ 1 then r else 0, (↑hU.unit⁻¹ : R) * (r • P.x (frob v.1)).trace, 0, ?_⟩
    have hη0' : P.η ⟨v.1, v.2⟩ = 0 := hη0
    unfold tameRel
    rw [hXτ, hxτ, hη0', hNval, Matrix.mul_one]
    simp only [chartLin, Pi.zero_apply, zero_smul, Finset.sum_const_zero, add_zero]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.val_zero, Fin.val_succ, Fin.succ_zero_eq_one, Fin.val_one, pow_zero, pow_one]
    have hz : ∀ i : Fin m, (if (i : ℕ) + 1 + 1 ≤ 1 then r else 0) • (P.x (frob v.1) - 1) ^ ((i : ℕ) + 1 + 1) = 0 := by
      intro i; rw [if_neg (by omega)]; exact zero_smul _ _
    rw [Finset.sum_eq_zero fun i _ => hz i]
    simp only [Nat.zero_le, le_refl, ↓reduceIte, add_zero, smul_sub]
    abel
  have hpair := ho ⟨v.1, hv⟩ X hXL
  have hyD : y ∈ Z1 (dualTraceZeroAdjointRep p hP.rep) v.1.place.D := Z1_anti le_top hy.1
  have hq : (⟨v.1.place, (tau v.1 : 𝔾 p), (frob v.1 : 𝔾 p)⟩ : Marked p).IsDeep D.K.G :=
    ⟨⟨hdeep.1, tau_isTau v hI, hφ⟩, hdeep⟩
  have key := pair_deep (K := D.K.K) (isDual hp hP.rep).toIsPairing hq hI hXZ hyD (τ := tau v.1) (φ := frob v.1) rfl rfl
  dsimp only at key
  have hτI : (tau v.1 : 𝔾 p) ∈ v.1.place.I := (Subgroup.mem_inf.1 (tau_isTau v hI).1).1
  have hyτ : y (tau v.1) = 0 := unram_new S₀ hS hSA hN hp P hP hη y hy ho v.1.place hvS hvS0 (tau v.1) hτI
  have hpair' : pair v.1.place (evB p (m + 1) R) X y = 0 := hpair
  rw [hpair', map_zero, hyτ, map_zero, map_zero, sub_zero, hXτ] at key
  have hρτ : dualTraceZeroAdjointRep p hP.rep (tau v.1) (y (frob v.1)) = y (frob v.1) := by
    ext M
    show y (frob v.1) (adHom P.x hP.rep.mul (x_one hP.rep) (tau v.1)⁻¹ M) = y (frob v.1) M
    congr 1; apply Subtype.ext; rw [adHom_val, inv_inv, hxτi, hxτ, Matrix.one_mul, Matrix.mul_one]
  rw [hρτ] at key
  exact key.symm

end ArtinAllFieldsProofs.TraceZeroAdjointModule.DualCocycleLocal
