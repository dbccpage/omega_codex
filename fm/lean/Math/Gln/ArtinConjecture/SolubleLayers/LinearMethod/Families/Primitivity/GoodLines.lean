import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Lines
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.SelmerDeterminant
namespace ArtinSoluble.C.Gal.LineConditions.SelmerKillingLines
open Lines Module GenPos MatRep Density
variable {p : ℕ} [Fact p.Prime] {A κ ι σ M : Type} [CommRing A] [CA.IsCNL A] [Field κ] [Algebra A κ] [Fintype ι] [DecidableEq ι] [Fintype σ]
  [DecidableEq σ] {K : LimitField p} {S T T' Z : Set (Place p)} {z : Place p} {Q : σ → Marked p} {ρ : MatRep K.toSubgroup Unit κ} {c : ι → 𝔾 p →₀ κ}
  {H : Subgroup K.toSubgroup} [Monoid M]

theorem shift (s : SahLemmaHypotheses ρ.lin H) {h} (hh : h ∈ ρ.cocycles A S) {g} (hg : g ∈ H) (γ) (n : ℕ) : h (g ^ n * γ) () = n * h g () + h γ () := by
  induction n with
  | zero => simp
  | succ n k => rw [pow_succ', mul_assoc, s.cocycle_mul (IsContCocycle.mul hh) hg, Pi.add_apply, k]; push_cast; ring

section
variable [CharP κ p] (m : K.toSubgroup →* M) (hm : ∀ T : Set (Place p), IsLevel K T → ∀ r : K.toSubgroup, ↑r ∈ ramKer K T → m r = 1) {g : K.toSubgroup}
  (hg : g ∈ H) (g0 : m (g ^ p) ≠ 1)
include hm hg g0

theorem exists_good (hH : IsDeepCoset T H 1) (hT : IsLevel K T') (le : T ⊆ T') (P : Point A ρ S Z z c Q) (hS : S ⊆ T') (s : SahLemmaHypotheses ρ.lin H)
    (s' : SahLemmaHypotheses (ρ.tate A).lin H) : ∃ (n : ℕ) (R : Fin n → Marked p), LineConditions.Ok T' H R ∧ (∀ j, m (inK _ (R j).φ) ≠ 1) ∧ Triv A ρ S Z c R .univ := by
  obtain ⟨n, R, ok, gd⟩ : ∃ (n : ℕ) (R : Fin n → Marked p), LineConditions.Ok T' H R ∧ ∀ j, m (inK _ (R j).φ) ≠ 1 :=
    ⟨0, ![], ⟨⟨(·.elim0), (·.elim0), (·.elim0)⟩, (·.elim0)⟩, (·.elim0)⟩
  induction hd : finrank κ (LineSelmerCocycles A ρ (S ∪ primes K R) Z c R .univ) using Nat.strong_induction_on generalizing n with | _ d ih
  by_cases t : Triv A ρ S Z c R .univ
  · exact ⟨n, R, ok, gd, t⟩
  obtain ⟨b, hb, e, recip⟩ := exists_dual (ok.point P hS s) .univ ∅ (.inr t)
  obtain ⟨h, hh, ne⟩ := SetLike.not_le_iff_exists.1 t
  obtain ⟨γ, hγ, g1, g2⟩ : ∃ γ ∈ H, h γ () ≠ 0 ∧ b γ () ≠ 0 := by
    have pr : (LinearMap.proj () : (Unit → κ) →ₗ[κ] κ) ≠ 0 := fun h => by simpa using LinearMap.congr_fun h 1
    obtain ⟨x, hx, a⟩ := s.exists_ne_zero (IsContCocycle.mul hh.1.1) (mt Bundle.mem_range_iff.2 ne) pr
    obtain ⟨y, hy, a'⟩ := s'.exists_ne_zero (IsContCocycle.mul hb.mem) (mt Bundle.mem_range_iff.2 hb.ne) pr
    by_contra! k
    have := k _ (mul_mem hx hy)
    rw [s.cocycle_mul (IsContCocycle.mul hh.1.1) hx, s'.cocycle_mul (IsContCocycle.mul hb.mem) hx, Pi.add_apply, Pi.add_apply,
      k x hx a, not_not.1 (mt (k y hy) a'), add_zero, zero_add] at this
    exact a' (this a)
  obtain ⟨γ, hγ, g1, g2, g3⟩ : ∃ γ ∈ H, h γ () ≠ 0 ∧ b γ () ≠ 0 ∧ m γ ≠ 1 := by
    by_cases e : m γ = 1
    · exact ⟨g ^ p * γ, mul_mem (pow_mem hg _) hγ, by simpa [shift s hh.1.1 hg], by simpa [shift s' hb.mem hg], by rwa [map_mul, e, mul_one]⟩
    · exact ⟨γ, hγ, g1, g2, e⟩
  obtain ⟨q, hq, new, hI, h1, r, hr, hφ⟩ := exists_new hH (Bundle.level hT R) (le.trans Set.subset_union_left) hγ
  obtain ⟨R', ok', eR, rfl⟩ : ∃ R' : Fin (n + 1) → _, LineConditions.Ok T' H R' ∧ (∀ j : Fin n, R' j.castSucc = R j) ∧ R' (.last n) = q :=
    ⟨_, ok.append ⟨new, fun _ => hq⟩, Fin.append_left _ _, Fin.append_right R (fun _ : Fin 1 => q) 0⟩
  have hU := Set.union_subset_union_left (primes K R) hS
  have std : Std K (S ∪ primes K R) (R' (.last n)) := ⟨new.anti hU, hI, h1⟩
  have val {π : MatRep K.toSubgroup Unit κ} {k} (hh : Nonzero A π (S ∪ primes K R) k) : k (inK K (R' (.last n)).φ) = k γ := by
    rw [hφ, IsContCocycle.mul hh.mem, IsContCocycle.ramKer (cocycles_mono hU hh.mem) (Bundle.level hT R).stable hr, map_zero, add_zero]
  have gd' : ∀ j, m (inK _ (R' j).φ) ≠ 1 := Fin.lastCases (by rwa [hφ, map_mul, hm _ (Bundle.level hT R) r hr, mul_one]) (by simpa only [eR])
  have := Selmer.finite_cocycles P.complex (Bundle.level P.level R) (P.rep.mono Set.subset_union_left)
  have : FiniteDimensional κ (LineSelmerCocycles A ρ (S ∪ primes K R) Z c R .univ) :=
    Submodule.finiteDimensional_of_le (S₂ := ρ.cocycles A (S ∪ primes K R)) fun _ h => h.1.1
  refine ih _ ((Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨fun k hk => ?_, h, hh, fun a => g1 ?_⟩)).trans_eq hd) _ R' ok' gd' rfl
  · have old : ∀ w, k (inK _ (gen R .univ w)) () = 0 := fun w => by simpa [gen, eR] using hk.2.2 w.castSucc
    have := recip _ std k ⟨⟨cocycles_mono (lev_succ eR fun _ => Fin.exists_castSucc_eq.2) hk.1.1, hk.1.2⟩, hk.2.1, old⟩
    rw [← lineSelmerCocycles_map (ok'.point P hS s) Fin.castSuccEmb eR]
    exact ⟨hk.1, hk.2.1, Fin.lastCases (by simpa [gen, val hb, g2] using this) (by simpa [gen, eR] using old)⟩
  · simpa [gen, val ⟨hh.1.1, ne⟩] using a.2.2 (.last n)

theorem exists_all {I : Type} (F : Finset I) {d : I → ℕ} {ρ : I → MatRep K.toSubgroup Unit κ} {c : ∀ i, Fin (d i) → 𝔾 p →₀ κ}
    (hH : IsDeepCoset S H 1) (hT : IsLevel K T) (le : S ⊆ T) (P : ∀ i, Point A (ρ i) S Z z (c i) Q) (s : ∀ i, SahLemmaHypotheses (ρ i).lin H)
    (s' : ∀ i, SahLemmaHypotheses ((ρ i).tate A).lin H) :
    ∃ (n : ℕ) (R : Fin n → Marked p), LineConditions.Ok T H R ∧ (∀ j, m (inK _ (R j).φ) ≠ 1) ∧ ∀ i ∈ F, ∃ J, Triv A (ρ i) S Z (c i) R J := by
  induction F using Finset.cons_induction with
  | empty => exact ⟨0, ![], ⟨⟨(·.elim0), (·.elim0), (·.elim0)⟩, (·.elim0)⟩, (·.elim0), by simp⟩
  | cons i F _ h =>
  obtain ⟨n, R, ok, gd, h⟩ := h
  have le' : S ⊆ T ∪ primes K R := le.trans Set.subset_union_left
  obtain ⟨n', R', ok', gd', t⟩ := exists_good m hm hg g0 hH (Bundle.level hT R) le' (P i) le' (s i) (s' i)
  have P (i) := (ok.append ok').point (P i) le (s i)
  refine ⟨_, _, ok.append ok', Fin.addCases (by simpa) (by simpa), (Finset.forall_mem_cons _ _).2 ⟨⟨.map (Fin.natAddEmb n) .univ, ?_⟩, fun j m => ?_⟩⟩
  · exact (lineSelmerCocycles_map (P i) _ (Fin.append_right _ _) _).trans_le t
  · obtain ⟨J, t⟩ := h j m
    exact ⟨J.map (Fin.castAddEmb n'), (lineSelmerCocycles_map (P j) _ (Fin.append_left _ _) _).trans_le t⟩
end

theorem defect (tc : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hz : z ∈ S \ pPlaces p) {n} (e : n = K.toSubgroup.index / 2) :
    Defect K S (S \ pPlaces p) z n :=
  ⟨tc, hS, (hS.1.diff (isLevel_pPlaces _).stable).stable, fun _ h => h.1, hz, 0, Fin.elim0, ⟨nofun, fun _ h => (h.1.2 h.2).elim, nofun⟩, by simpa⟩

theorem lead {B R : Type} [CommRing B] [CA.IsCNL B] [CommRing R] [IsDomain R] (hp : p ≠ 2) (P : Point A ρ S (S \ pPlaces p) z c Q) {J}
    (t : Triv A ρ S (S \ pPlaces p) c Q J) (hT : IsLevel K T) (le : S ∪ primes K Q ⊆ T)
    (un : ∀ w ∈ T \ (S ∪ primes K Q), ∀ φ : K.toSubgroup, w.IsFrob K φ → ρ φ () () ≠ 1) (j : B →+* A) [IsLocalHom j]
    {r : MatRep K.toSubgroup Unit B} (rep : r.IsRep B T) (hr : ∀ g, algebraMap A κ (j (r g () ())) = ρ g () ()) {Δ : (ι → 𝔾 p) → B}
    (hΔ : IsGal B r T (T \ pPlaces p) z Δ) (F : B →+* R) (ε : R →+* κ) (hF : ∀ b, ε (F b) = algebraMap A κ (j b)) {c' : ι → 𝔾 p →₀ R}
    (hc : ∀ i g, ε (c' i g) = c i g) (hτ : ∀ w, F (r (inK _ (Q w).τ) () ()) = 1 ↔ w ∉ J) (hφ : ∀ w, F (r (inK _ (Q w).φ) () ()) = 1 ↔ w ∈ J) :
    app (F ∘ Δ) c' ≠ 0 := by
  have hS := P.level
  have new := P.new
  obtain ⟨k, kQ⟩ := Set.union_subset_iff.1 le
  have hQ : IsPrimeSet K (primes K Q) := System.isPrimeSet_iUnion _
  have dj : ∀ w ∈ S, w ∉ primes K Q := fun w h e => by
    obtain ⟨i, g, hg, rfl⟩ := Set.mem_iUnion.mp e
    exact new.not_mem i ((hS.stable.smul_mem_iff hg).mp h)
  have ln (w) : ρ (inK _ (Q w).τ) () () = 1 ∧ ρ (inK _ (Q w).φ) () () = 1 := by
    rw [P.line, inK_of_mem (new.deep w).isTau.1.2, P.rep.unr _ ⟨_, new.not_mem w, (new.deep w).isTau.1.1⟩]; simp
  have rS := P.rep.mono (Set.subset_union_left (t := primes K Q))
  obtain ⟨Δ₀, -, h₀⟩ := exists_plucker hp P.1 rS new
  replace h₀ : IsGal _ ρ _ _ z Δ₀ := h₀ _ (.id _ _) ln
  have eT : T \ primes K Q ∪ primes K Q = T := Set.diff_union_of_subset kQ
  have df := P.1.mono (T := T \ primes K Q) ⟨hT.1.diff hQ.stable, fun w h => ⟨hT.2 h, dj w (hS.2 h)⟩⟩ fun w h => ⟨k h, dj w h⟩
  obtain ⟨Δ₁, h₁, h₂⟩ := exists_plucker (Q := Q) hp df (rep.mono eT.ge)
    ⟨new.deep, fun i h => h.2 (Set.mem_iUnion.mpr ⟨i, Place.mem_prime_self _ _⟩), new.inj⟩
  rw [eT] at h₁ h₂
  replace h₂ : IsGal A ρ T (S \ pPlaces p ∪ T \ (S ∪ primes K Q)) z (ε ∘ F ∘ Δ₁) := by
    let _ := (ε.comp F).toAlgebra
    have e (g) := (hF _).trans (hr g)
    have := (h₂ κ ⟨ε.comp F, fun _ => rfl⟩ fun w => (ln w).imp (e _).trans (e _).trans).map hT.1 df.stable (rep.map _) (.id _) j hF
    convert this using 1
    · exact MonoidHom.ext fun g => Matrix.ext fun _ _ => (e g).symm
    · rw [Set.diff_diff, Set.union_comm S]
    · rfl
  rw [show S \ pPlaces p ∪ (T \ primes K Q) \ S ∪ primes K Q = T \ pPlaces p by
    ext w; have := @kQ w; have := @k w; have := hS.2 (a := w); have := dj w
    simp only [Set.mem_union, Set.mem_diff]; grind only] at h₁
  obtain ⟨m, v, hv⟩ := (hT.1.diff (hS.union hQ).stable).exists_reps
  choose φ fr using fun i => (v i).exists_isFrob K
  obtain ⟨u₁, e₁⟩ := (h₀.level (hS.union hQ).stable hT.stable P.stable (fun _ h => .inl h.1) le P.mem rS hv (φ := fun i => ⟨_, (fr i).mem⟩) fr).unique h₂
  have ne : ε (num (F ∘ Δ₁) c' Q J) ≠ 0 := by
    rw [num, map_app, e₁, app_mul, app_mul]
    refine mul_ne_zero u₁.ne_zero (mul_ne_zero (Finset.prod_ne_zero_iff.2 fun i _ => sub_ne_zero.2 (un _ (hv.mem i) _ (fr i)).symm) ?_)
    exact (congrArg _ (funext (Sum.rec (fun i => Finsupp.ext (hc i)) (by simp)))).trans_ne ((num_ne_iff P h₀ J).2 t)
  obtain ⟨u, e⟩ := h₁.unique hΔ
  have : F ∘ Δ = fun g => F u * app (F ∘ Δ₁) (Sum.elim (fun i => .single (g i) 1) fun w =>
      Gal.line (Q w) (F (r (inK _ (Q w).τ) () ()) - 1) (1 - F (r (inK _ (Q w).φ) () ()))) := funext fun g => by
    rw [e, Function.comp, map_mul, map_app]
    congr 2 with (i | w) : 1
    · simp
    · simp only [Sum.elim_inr, Gal.line, Finsupp.mapRange_add F.map_add, Finsupp.mapRange_single, map_sub, map_one]
  rw [this, app_mul, app_app, app_line, Fintype.sum_eq_single J]
  · refine mul_ne_zero (u.isUnit.map F).ne_zero (mul_ne_zero (ne_zero_of_map ne) ?_)
    simp [Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : R)), hτ, hφ]
  · refine fun I n => mul_eq_zero_of_right _ ?_
    simp only [mul_eq_zero, Finset.prod_eq_zero_iff, sub_eq_zero, eq_comm (a := (1 : R)), hτ, hφ, Finset.mem_compl]
    by_contra! h
    exact n (Finset.ext fun w => ⟨h.1 w, not_imp_not.1 (h.2 w)⟩)

end ArtinSoluble.C.Gal.LineConditions.SelmerKillingLines
