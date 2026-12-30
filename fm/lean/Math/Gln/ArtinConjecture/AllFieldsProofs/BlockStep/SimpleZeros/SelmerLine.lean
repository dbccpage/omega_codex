import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.SelmerBundles.SelmerVanishing
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.SelmerAtPoints
set_option autoImplicit false
set_option maxSynthPendingDepth 3

noncomputable section
namespace ArtinAllFieldsProofs.CharacterZeros
open ArtinSoluble MatRep Lines Charts Module Matrix

variable {p : ℕ} [Fact p.Prime] {ν A κ : Type} [Fintype ν] [DecidableEq ν] [CommRing A] [IsLocalRing A] [IsNoetherianRing A]
  [IsAdicComplete (IsLocalRing.maximalIdeal A) A] [Field κ] [Algebra A κ] {K : LimitField p} {ρ : MatRep K.toSubgroup ν κ}
  {E : ImagQuad p} {S Z : Set (Place p)} {ℓ : ν → κ} {𝒞 : Set (Marked p)}

theorem exists_line_of_finrank (h𝒞 : ρ.SeesPairs A S 𝒞 ℓ) (hp : p ≠ 2) (hZ : IsBalanced E K S Z) (hρ : ρ.IsRep A S)
    (reg : ∀ v ∈ Z, localInv ρ.lin v = ⊥) (reg' : ∀ v ∈ S \ Z, localInv (ρ.tate A).lin v = ⊥)
    (one : finrank κ (ρ.SelmerClasses A S Z) = 1) :
    ∃ q ∈ 𝒞, ρ.Lined A E S Z (fun _ : Fin 1 => q) (fun _ => ℓ) ∧
      ρ.galVec A S Z (fun _ : Fin 1 => q) (fun _ => ℓ) (sel Finset.univ) ≠ 0 := by
  have : CA.IsCNL A := ⟨⟩
  have hd := Selmer.finrank_Sel_regular hp hZ hρ (Q := ∅) (w := Empty.elim) ⟨nofun, nofun, nofun⟩ (by simp) reg
    fun v hv => reg' v hv.1
  obtain ⟨n, Q, e, hQ, hI, hL, he, h1, h2⟩ := Bundle.exists_lines (U := ρ.selmerCocyclesTrivialOn A S Z)
    (U' := (ρ.tate A).selmerCocyclesTrivialOn A S (S \ Z)) h𝒞 hp hZ hρ inf_le_left inf_le_left hd.le
  have kill : ∀ h ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z, (∀ i, ℓ ⬝ᵥ h (inK K (Q i).φ) = 0) →
      h ∈ LinearMap.range (cobd ρ.lin) := fun h hh hf => h1 h ⟨Bundle.mem_cocycles_of_s hL hh.1 fun i => by
    obtain ⟨h', hh', hf'⟩ := h2 (Pi.single i 1)
    obtain ⟨ψ⟩ := padicHom_nonempty hρ.p_mem
    have hc : h' ∈ (ρ.tate A).cocycles A (S ∪ primes K Q) := cocycles_mono Set.subset_union_left hh'.1
    have hN : IsNew K.toSubgroup ∅ Q := ⟨hL.new.deep, fun _ => id, hL.new.inj⟩
    have := Bundle.recip hp hZ.le (Bundle.level hZ.level Q) (hρ.mono Set.subset_union_left) hN hI (Z₂ := S \ Z)
      (fun v hv => hv.elim (fun hv => (em (v ∈ Z)).elim (fun a => .inl (.inl a)) fun a => .inl (.inr ⟨hv, a⟩)) .inr) hh ⟨hc, hh'.2⟩ ψ
    simpa [Bundle.pair_line hL he hh.1 hc, hf, hf', Pi.single_apply,
      Bundle.wt_ne_zero ψ (hL.new.deep i) (hI i)] using this, hh.2⟩ hf
  have gv : ρ.galVec A S Z Q (fun _ => ℓ) (sel Finset.univ) ≠ 0 :=
    (hL.galVec_ne_zero_iff reg _).2 fun k hk a => kill k hk (by simpa [sel] using a)
  have one' : finrank κ ((ρ.tate A).SelmerClasses A S (S \ Z)) = 1 := by simpa [one] using hd.symm
  have n0 : n ≠ 0 := by
    rintro rfl
    have : ρ.SelmerClasses A S Z = ⊥ := by
      rw [Submodule.eq_bot_iff]
      rintro _ ⟨h, hh, rfl⟩
      exact (Submodule.Quotient.mk_eq_zero _).2 (h1 h hh fun i => i.elim0)
    rw [this, finrank_bot] at one
    exact zero_ne_one one
  have key : ∀ i (x : ν → κ), e i ⬝ᵥ ((ρ.tate A) (inK K (Q i).φ) *ᵥ x - x) = 0 := fun i x => by
    have hε : eps p ((inK K (Q i).φ : K.toSubgroup) : 𝔾 p) = 1 := by
      rw [inK_of_mem (hL.new.deep i).isFrob.1]
      exact (hL.new.deep i).deep.2 ⟨(hL.new.deep i).isFrob.mem_D, (hL.new.deep i).isFrob.1⟩
    have hinv : ρ (inK K (Q i).φ)⁻¹ *ᵥ e i = e i := by
      have := congrArg (ρ (inK K (Q i).φ)⁻¹ *ᵥ ·) (he i).2
      simp only [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec] at this
      exact this.symm
    rw [tate_apply, epsChar_eq_one hε, dotProduct_sub, dotProduct_mulVec, Units.val_one, one_smul, vecMul_transpose,
      hinv, sub_self]
  let Φ : ((K.toSubgroup → ν → κ) ⧸ LinearMap.range (cobd (ρ.tate A).lin)) →ₗ[κ] (Fin n → κ) :=
    Submodule.liftQ _ (LinearMap.pi fun i => dotProductBilin κ κ (e i) ∘ₗ LinearMap.proj (inK K (Q i).φ)) (by
      rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      funext i
      simpa using key i x)
  have hΦ : ((ρ.tate A).SelmerClasses A S (S \ Z)).map Φ = ⊤ := by
    rw [eq_top_iff]
    intro c _
    obtain ⟨h', hh', hc⟩ := h2 c
    exact ⟨_, ⟨h', hh', rfl⟩, funext fun i => by simpa [Φ] using hc i⟩
  have : Module.Finite κ ((ρ.tate A).SelmerClasses A S (S \ Z)) := Module.finite_of_finrank_eq_succ one'
  have le := Submodule.finrank_map_le Φ ((ρ.tate A).SelmerClasses A S (S \ Z))
  rw [hΦ, finrank_top, Module.finrank_fin_fun, one'] at le
  obtain rfl : n = 1 := by omega
  have eQ : Q = fun _ => Q 0 := funext fun i => congrArg Q (Subsingleton.elim i 0)
  rw [eQ] at hL gv
  exact ⟨Q 0, hQ 0, hL, gv⟩
