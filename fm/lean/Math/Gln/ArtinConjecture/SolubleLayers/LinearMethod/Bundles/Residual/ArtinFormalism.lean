import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.Tower
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.LeadingForms.GoodPrimes
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.KidaCongruence
import Gln.ArtinConjecture.SolubleLayers.FittingIdeals.Reduction.Lines
noncomputable section
namespace ArtinSoluble.L.SliceTheory
open Function Lines Expansion
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {X : R.Slice D.toR} {M : Meas X} {L : D.Layer} {Q : Finset D.Probe} {S Z : Set (Place p)} {w : Place p}

open System in
theorem eul_two {A C : Type} [CommRing A] [CommRing C] {L : LimitField p} (hL : L = D.Kω) {θ : Bool → System D.K.toSubgroup A} {θ' : System L.toSubgroup A}
    (h : ∀ b, (θ b).NormRel S) (h' : θ'.NormRel S) (f : Iwasawa A (Cl D.K.toSubgroup S) →+* C) (f' : Iwasawa A (Cl L.toSubgroup S) →+* C)
    (hZ : IsPrimeSet D.K Z) (hS : ∀ w ∈ Z, w ∉ S) (ρ : MatRep D.GK (ZMod p) C)
    (e : ∀ b, ∀ w ∈ Z, ∀ φ : D.GK, w.IsFrob D.K φ → f ((θ b).euler S w φ) = (1 - (D.branch C b φ : C) • ρ φ).det)
    (e' : ∀ w ∈ Z, ∀ φ : D.GK, w.IsFrob L φ → f' (θ'.euler S w φ) = (1 - ρ φ).det) : f' (θ'.eul S Z) = ∏ b, f ((θ b).eul S Z) := by
  have le : L ≤ D.K := hL ▸ Fld.le_K .Kω
  have hu (w : Place p) : w.Unram D.K L := hL ▸ R.Red.unram_top (S := ∅) w id
  refine prime_induction (P := fun Z => f' (θ'.eul S Z) = ∏ b, f ((θ b).eul S Z)) hZ (by simp) fun Y _ hY w hw hwY ih => ?_
  have hW := w.isPrimeSet_prime D.K
  have dj := disjoint_prime hY.stable hwY
  simp only [eul_union _ hY hW dj, θ'.eul_union (hY.mono le) (hW.mono le) dj, map_mul, Finset.prod_mul_distrib, ih]
  refine congrArg _ ?_
  obtain ⟨n, v, hv⟩ := (hW.mono le).exists_reps
  have vZ i : v i ∈ Z := prime_subset hZ.stable hw (hv.mem i)
  have ex i : ∃ φ : D.GK, (v i).IsFrob D.K φ := ((v i).exists_isFrob D.K).elim fun φ h => ⟨⟨φ, h.1⟩, h⟩
  choose φ hφ using ex
  have hψ i := (hφ i).pow le (hu _)
  have eb i b : f ((θ b).eul S (w.prime D.K)) = (1 - (((cond b (D.ω (φ i)) 1 : ℤˣ) : ℤ) : C) • ρ (φ i)).det := by
    rw [← Place.prime_eq_of_mem (hv.mem i), (h b).eul_prime (hS _ (vZ i)) (hφ i), e b _ (vZ i) _ (hφ i), R.Red.coe_branch ⊤]; cases b <;> rfl
  have dv i k : L.toSubgroup.relIndex ((v i).D ⊓ D.K) ∣ k ↔ D.ω (φ i) ^ k = 1 := by
    rw [← (hφ i).pow_mem_iff le (hu _), hL, D.mem_Kω, ← Subgroup.coe_pow, ← (⊤ : D.Layer).ωGal_toGal, map_pow, map_pow]
    exact and_iff_right (φ i ^ k).2
  have sum := (hv.sum_relIndex le).trans (show L.toSubgroup.relIndex D.K = 2 by rw [hL, R.Red.relIndex_Kω])
  rw [h'.eul_eq_prod (hW.mono le).stable hv hψ fun i => hS _ (vZ i), map_prod]
  refine (Finset.prod_congr rfl fun i _ => e' _ (vZ i) (φ i ^ L.toSubgroup.relIndex ((v i).D ⊓ D.K)) (hψ i)).trans ?_
  have pos i := Nat.pos_of_dvd_of_pos ((dv i 2).2 (Int.units_sq _)) two_pos
  have : n ≤ 2 := by simpa using (Finset.sum_le_sum fun i _ => pos i).trans sum.le
  interval_cases n
  · simp at sum
  · rw [Fin.sum_univ_one] at sum
    have := (Int.units_eq_one_or (D.ω (φ 0))).resolve_left fun k => absurd (sum ▸ (dv 0 1).2 (by simpa)) (by decide)
    rw [Fin.prod_univ_one, sum, Fintype.prod_bool, eb 0, eb 0, ← Matrix.det_mul, this, map_pow]; congr 1; simp; noncomm_ring
  · rw [Fin.sum_univ_two] at sum
    have one : ∀ i, L.toSubgroup.relIndex ((v i).D ⊓ D.K) = 1 := Fin.forall_fin_two.2 (by have := pos 0; have := pos 1; omega)
    have := (dv 0 1).1 (one 0).dvd
    rw [pow_one] at this
    rw [Fin.prod_univ_two, one, one, Fintype.prod_bool, eb 0, eb 1, this]; simp

variable {κ : Type} [Field κ] [Algebra (Iwasawa X.Λbar D.Γ) κ] (ψ : (⊥ : LagrangianBundles.Lev D).edge.𝔸 X.Λ →+* κ)
  (hψ : ∀ a : Iwasawa X.Λ (D.T (⊥ : LagrangianBundles.Lev D).S), ψ (algebraMap _ _ a) = algebraMap (Iwasawa X.Λbar D.Γ) κ (Iwasawa.mapCoeff D.Γ (Ideal.Quotient.mk X.𝔓) a))

abbrev gaussTw (T : KuriharaNumbers.KuriharaLevel D.K) : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ κ := (antiTw (S := ⊥) X le_rfl T T.level.pPlaces_subset).map ψ

theorem gaussTw_ch_probe_eq_one (T) (q : D.Probe) : (gaussTw ψ T).ch q.φ = 1 := (congrArg ψ (antiTw_ch_probe_eq_one (S := ⊥) T.level.pPlaces_subset q)).trans ψ.map_one

namespace Meas.Layers
variable (hM : M.Layers) (s : L.Safe) {T : KuriharaNumbers.KuriharaLevel D.K}
include hM

theorem barAt_eulerK (h : pPlaces p ⊆ S) (n : w ∉ D.pR) (t b) (φ : D.GK) (f : w.IsFrob D.K φ) :
    X.barAt le_rfl h ((M.baseFieldSystem t b).base.euler S w φ) = (1 - (D.branch (Iwasawa X.Λbar D.Γ) b φ).1 • D.Vtw X.toSliceRing D.toΓ φ).det := by
  have e : (M.baseFieldSystem t b).base.H w = D.eulerPoly b φ (X.H w) := hM.H_K ▸ M.sys_frob t b .K (n ∘ .inl) f
  have c : (X.barAt le_rfl h).comp (algebraMap X.Λ _) = (algebraMap X.Λbar _).comp (Ideal.Quotient.mk X.𝔓) :=
    RingHom.ext fun a => by rw [RingHom.comp_apply, R.Slice.barAt_apply, AlgHom.commutes, Iwasawa.mapCoeff_algebraMap]; rfl
  have k {C : Type} [CommRing C] (j : X.Λbar →+* C) (x : C) (N : Matrix _ _ C) (hN : ∀ i k, N i k = x * j (X.V φ i k)) :
      (((D.eulerPoly b φ (X.H w)).map (Ideal.Quotient.mk X.𝔓)).map j).eval x = (1 - (D.branch C b φ).1 • N).det := by
    rw [R.Setting.eulerPoly, Polynomial.map_comp, hM.H_axis w n φ f, Polynomial.map_mul, Polynomial.map_C, (Ideal.Quotient.mk X.𝔓).map_mul, R.Red.mk_sqrtEps,
      Polynomial.eval_map, Polynomial.eval₂_comp, R.Red.coe_branch ⊤, R.Red.coe_branch ⊤]
    refine ((Polynomial.eval₂RingHom j _).map_det _).trans (congrArg _ (Matrix.ext fun i k => ?_))
    by_cases h : i = k <;> simp [hN, h, ← Polynomial.eval_map] <;> ring
  rw [System.apply_euler, e, c, ← Polynomial.map_map, R.Slice.barAt_apply, Iwasawa.push_of, Iwasawa.mapCoeff_of, cl_coe, R.Red.toTorus_toCl]
  exact k _ _ _ (R.Red.VT_apply_eq_of_mul_algebraMap X φ)

theorem omega_at (top : L = ⊤) (hQ : L.Splits Q) (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ κ) (hR : D.pR ⊆ x.T.S)
    (tB : ∀ t b, (M.baseFieldSystem t b).Thru x (R.Red.marksK Q)) (tL : ∀ t, (M.layerSystem t s).Thru (x.res L.le_K) (marks L Q))
    (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ)) (eB : ∀ a, x.iwasawaTwist a = algebraMap (Iwasawa X.Λbar D.Γ) κ (X.barAt le_rfl x.T.level.pPlaces_subset a))
    (eL : ∀ t Z, IsPrimeSet L.U.toSubgroup Z → (M.layerSystem t s).eul (x.res L.le_K) Z = algebraMap _ κ (M.eulBar s Z)) :
    ∃ (b : Bool → κ) (u : X.Λˣ), b true * b false = x.coef u ∧ ∀ t α β, form ((M.layerSystem t s).lead (x.res L.le_K) (marks L Q)) (α ∘ Prod.fst) (β ∘ Prod.fst) =
      b t * ∏ c, form ((M.baseFieldSystem t c).lead x (R.Red.marksK Q)) α β := by
  obtain ⟨T, f, -⟩ := (tB true true).exists_free
  have le : x.T ≤ T := Lead.le_plus.trans f.le
  have k : IsPrimeSet D.K.toSubgroup (T.S \ (x.T.S ∪ primes D.K (R.Red.marksK Q))) := Lead.ps T.lev (Lead.plus x.T.lev (R.Red.marksK Q))
  obtain ⟨b, v, e, h⟩ := hM.congrω T fun _ m => le (hR (.inr m))
  have h' (F : Fld D) (e : F = .Kω) t : KuriharaNumbers.norm T F.le_K (M.Θ t false F _) = b t * ∏ c, M.Θ t c .K T := by subst e; exact h t
  refine ⟨fun t => x.f (KuriharaNumbers.lower le (b t)), v, balanced_at le e, fun t α β => ?_⟩
  have := (tB t true).artin L.le_K (tL t) Prod.fst (fun z => ⟨_, (L.lift z.2).2, rfl⟩) (tB t) (r := 0) (β := b t)
    (by subst top; exact (Fintype.card_prod ..).trans (congrArg _ (Fintype.card_eq_nat_card.trans R.Red.relIndex_Kω))) Nat.cast_zero f le
    (by rw [Nat.cast_zero, zero_dvd_iff, sub_eq_zero]; exact h' (.of (lay s)) (by subst top; rfl) t) α β
  have pr : primes L.U (marks L Q) = primes D.K (R.Red.marksK Q) := by rw [primes_marks hQ]; ext; simp [primes, R.Setting.primesUnderProbes, R.Red.marksK]
  rw [pr, eL _ _ (k.mono L.le_K), Finset.prod_mul_distrib, mul_left_comm] at this
  have n w (m : w ∈ T.S \ (x.T.S ∪ primes D.K (R.Red.marksK Q))) : w ∉ D.pR := (m.2 <| .inl <| hR ·)
  refine mul_left_cancel₀ ((map_ne_zero_iff _ inj).2 (hM.eulBar_notMem s (y := ⊥) fun w m => ⟨(n w m <| X.level_subset L ·),
    .inr (R.Setting.harmless_bot.2 (Lead.good_of_gen (f.gen m) (n w m ∘ .inl)).1)⟩)) (this.trans (congrArg (· * _) ?_))
  simp only [KuriharaNumbers.Sys.eul, eB]
  rw [← map_prod, M.eulBar_eq s x.T.level.pPlaces_subset (k.mono L.le_K)]
  exact congrArg _ (.symm <| eul_two (L := L.U) (top ▸ rfl) (fun b => (tB t b).norm.base) (tL true).norm.base _ _ k (fun _ m => m.2 ∘ .inl) _
    (fun b w m => hM.barAt_eulerK _ (n w m) t b) fun w m => hM.barAt_euler s _ (n w m <| X.level_subset L ·))

theorem thru_gauss (hQ : L.Splits Q) (r : IsRamifiedLevel L T) (t b) : (M.baseFieldSystem t b).Thru (gaussTw ψ T) (R.Red.marksK Q) := by
  have := hM.baseFieldSystem_through_mul_ofGal hQ (x := gaussTw ψ T) r (gaussTw_ch_probe_eq_one ψ T) t (η := 1) b ⟨0, by simp⟩
  rwa [KuriharaNumbers.BoundaryTwist.mul_congr (η' := 1) _ (by simp [ofGal]), KuriharaNumbers.BoundaryTwist.mul_one] at this

variable (inj : Injective (algebraMap (Iwasawa X.Λbar D.Γ) κ))
include hψ inj

theorem omega_level (top : L = ⊤) (hQ : L.Splits Q) (r : IsRamifiedLevel L T) :
    ∃ (b : Bool → κ) (u : Iwasawa X.Λbar D.Γ), IsUnit u ∧ b true * b false = algebraMap _ κ u ∧ ∀ t α β,
      algebraMap _ κ (M.eulBar s (T.S \ (layerLevel X L ⊥).S)) * form (fun J => ψ (M.layerLeadingForm ⊥ L Q t J)) (α ∘ Prod.fst) (β ∘ Prod.fst) =
        b t * ∏ c, form ((M.baseFieldSystem t c).lead (gaussTw ψ T) (R.Red.marksK Q)) α β := by
  have key (T : KuriharaNumbers.KuriharaLevel L.U) (hR : D.pR ⊆ T.S) (g : AllGood D T.S) (x : KuriharaNumbers.BoundaryTwist D.B L.U X.Λ κ)
      (e : x = (antiTw (S := ⊥) X L.le_K T T.level.pPlaces_subset).map ψ) : (∀ t, (M.layerSystem t s).Thru x (marks L Q)) ∧
      (∀ t Z, IsPrimeSet L.U.toSubgroup Z → (M.layerSystem t s).eul x Z = algebraMap _ κ (M.eulBar s Z)) ∧
      ∀ t J, (M.layerSystem t s).lead x (marks L Q) J = algebraMap _ κ (M.eulBar s (T.S \ (layerLevel X L ⊥).S)) * ψ (M.layerLeadingForm ⊥ L Q t J) := by
    subst e
    have l : (layerLevel X L ⊥).S ⊆ T.S := Set.union_subset T.level.pPlaces_subset ((X.level_subset L).trans hR)
    have h (Z) : ψ (algebraMap _ _ (M.layerEulerFactor ⊥ s Z)) = algebraMap _ κ (M.eulBar s Z) := hψ _
    exact ⟨fun t => (hM.layerSystem_through_anticyclotomicTwist s hQ t l g).map ψ, fun t Z k => (congrArg ψ (anti_eul (S := ⊥) L.le_K T.level.pPlaces_subset (M.layerSystem t s) k)).trans (h Z),
      fun t J => by rw [(hM.layerSystem_through_anticyclotomicTwist s hQ t l g).lead_map, hM.lead_eq s hQ t l g, map_mul, h]⟩
  have rm {A : Type} [CommRing A] (x : KuriharaNumbers.BoundaryTwist D.B D.K X.Λ A) (j : A →+* κ) : (x.map j).res L.le_K = (x.res L.le_K).map j := rfl
  obtain ⟨l1, l2, l3⟩ := key (T.res L.le_K) r.1 r.2.2 _ ((rm _ ψ).trans (congrArg (KuriharaNumbers.BoundaryTwist.map · ψ) (anti_res (S := ⊥) le_rfl T.level.pPlaces_subset L.le_K)))
  obtain ⟨b, v, e, h⟩ := hM.omega_at s top hQ _ (by exact r.1) (hM.thru_gauss ψ hQ r) l1 inj
    (fun a => by exact (congrArg ψ (anticyclotomicTwist_iwasawa_apply (S := ⊥) le_rfl T.level.pPlaces_subset a)).trans (hψ _)) l2
  exact ⟨b, _, (v.isUnit.map (algebraMap _ (Iwasawa X.Λ D.Γ))).map (Iwasawa.mapCoeff D.Γ (Ideal.Quotient.mk X.𝔓)),
    e.trans ((congrArg ψ (anti_coef (S := ⊥) le_rfl T.level.pPlaces_subset v.1)).trans (hψ _)), fun t α β => by
      have := h t α β
      rwa [funext (l3 t), ← mul_form] at this⟩

theorem layerLeadingForm_slopes_eq_pow (hQ : L.Splits Q) (r : IsRamifiedLevel L T) : ∃ (m : ℕ) (b : Bool → κ) (u : Iwasawa X.Λbar D.Γ), Fintype.card L.Gal = 2 * m ∧ IsUnit u ∧
    b true * b false = algebraMap _ κ u ∧ ∀ t (x : Q → κ), algebraMap _ κ (M.eulBar s (T.S \ (layerLevel X L ⊥).S)) * ∑ J, ψ (M.layerLeadingForm ⊥ L Q t J) * ∏ z ∈ J, x z.1 =
      b t * (∏ c, ∑ J, (M.baseFieldSystem t c).lead (gaussTw ψ T) (R.Red.marksK Q) J * ∏ z ∈ J, x z) ^ m := by
  obtain ⟨B, top⟩ : ∃ B : D.Layer, B = ⊤ := exists_eq
  have l : L ≤ B := top ▸ le_top
  obtain ⟨b, u, hu, e, h⟩ := hM.kida_level s ψ hψ l hQ (T.res B.le_K) r.1 (fun w n g m => r.2.1 w n ⟨m.1, B.le_K m.2⟩) r.2.2
  obtain ⟨c, v, hv, f, k⟩ := hM.omega_level ψ hψ (s.mono l) inj top (hQ.mono l) ⟨r.1, fun w n g m => l (r.2.1 w n m), r.2.2⟩
  have hm : Fintype.card L.Gal = 2 * L.U.toSubgroup.relIndex B.U := by
    rw [top, ← R.Red.relIndex_Kω (D := D.toR), mul_comm]
    exact Fintype.card_eq_nat_card.trans (Subgroup.relIndex_mul_relIndex L.U.toSubgroup D.Kω.toSubgroup D.K.toSubgroup L.le_Kω (Fld.le_K .Kω)).symm
  generalize L.U.toSubgroup.relIndex B.U = m at h hm
  refine ⟨m, fun t => b t * c t ^ m, _, hm, hu.mul (hv.pow m), by rw [map_mul, map_pow, ← e, ← f]; ring, fun t x => ?_⟩
  simpa only [form, mono, comp_apply, Pi.one_apply, Finset.prod_const_one, mul_one, mul_pow, mul_assoc, KuriharaNumbers.KuriharaLevel.res_S, Prod.map_fst, id] using
    (h t _ _).trans (congrArg (b t * · ^ m) (k t x 1))

end ArtinSoluble.L.SliceTheory.Meas.Layers
