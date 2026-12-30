import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.LinesDual
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms
import Gln.ArtinConjecture.SolubleLayers.CharacterMainConjecture.GaloisForms.Plucker

noncomputable section
namespace ArtinSoluble.C.Gal.LineConditions
open Lines Module GenPos MatRep Density Charts
open scoped symmDiff

variable {p : ℕ} [Fact p.Prime] {A κ ι σ σ' : Type} [CommRing A] [Field κ] [Algebra A κ] [DecidableEq σ] [DecidableEq σ'] {K : LimitField p}
  {S T T' Z : Set (Place p)} {z : Place p} {Q : σ → Marked p} {Q' : σ' → Marked p} {ρ : MatRep K.toSubgroup Unit κ} {c : ι → 𝔾 p →₀ κ} {J : Finset σ}
  {H : Subgroup K.toSubgroup}

variable (A) in
abbrev Triv (ρ : MatRep K.toSubgroup Unit κ) (S Z : Set (Place p)) (c : ι → 𝔾 p →₀ κ) (Q : σ → Marked p) (J : Finset σ) : Prop :=
  LineSelmerCocycles A ρ (S ∪ primes K Q) Z c Q J ≤ LinearMap.range (cobd ρ.lin)

def Ok (T : Set (Place p)) (H : Subgroup K.toSubgroup) {n : ℕ} (R : Fin n → Marked p) : Prop := IsNew K T R ∧ ∀ j, R j ∈ coset H 1

theorem Ok.append {n m} {R : Fin n → _} {R' : Fin m → _} (h : Ok T H R) (h' : Ok (T ∪ primes K R) H R') : Ok T H (Fin.append R R') := by
  refine ⟨?_, Fin.addCases (by simpa using h.2) (by simpa using h'.2)⟩
  convert (new_sum h.1 h'.1).comp finSumFinEquiv.symm.toEmbedding
  exact funext (Fin.addCases (by simp) (by simp))

theorem Ok.line {n} {R : Fin n → _} (h : Ok T H R) (s : SahLemmaHypotheses ρ.lin H) (j) : ρ (inK K (R j).φ) = 1 := by
  obtain ⟨γ, hγ, e⟩ := h.2 j
  rw [e, inK_coe, mul_one]
  exact Matrix.ext_iff_mulVec.2 fun x => by simpa using LinearMap.congr_fun (s.trivial γ hγ) x

theorem gen_map (e : σ ↪ σ') (he : ∀ i, Q' (e i) = Q i) (J : Finset σ) (w) : gen Q' (J.map e) (e w) = gen Q J w := by simp [gen, he]

theorem not_mem_lev (h : IsNew K S Q') {e : σ → σ'} (he : ∀ i, Q' (e i) = Q i) {o} (ho : ∀ i, e i ≠ o) : (Q' o).w ∉ S ∪ primes K Q :=
  fun a => a.elim (h.not_mem o) fun a => by
    obtain ⟨i, g, hg, a⟩ := Set.mem_iUnion.1 a
    exact ho i (h.inj _ _ g hg (by rwa [he]))

theorem lev_succ {e : σ → σ'} (he : ∀ i, Q' (e i) = Q i) {o} (hs : ∀ a ≠ o, ∃ i, e i = a) :
    S ∪ primes K Q' ⊆ S ∪ primes K Q ∪ primes K fun _ : Fin 1 => Q' o := by
  refine Set.union_subset (fun _ h => .inl (.inl h)) (Set.iUnion_subset fun a v hv => ?_)
  obtain rfl | ha := eq_or_ne a o
  · exact .inr (Set.mem_iUnion.2 ⟨0, hv⟩)
  · obtain ⟨i, rfl⟩ := hs a ha
    exact .inl (.inr (Set.mem_iUnion.2 ⟨i, he i ▸ hv⟩))

variable [CA.IsCNL A] [Fintype ι] [DecidableEq ι] [Fintype σ] [Fintype σ']

variable (A κ) in
theorem Ok.exists_succ {n} {R : Fin n → _} (h : Ok T' H R) (hH : IsDeepCoset T H 1) (hT : IsLevel K T') (le : T ⊆ T') {γ} (hγ : γ ∈ H) :
    ∃ R' : Fin (n + 1) → _, Ok T' H R' ∧ (∀ j : Fin n, R' j.castSucc = R j) ∧ ∀ U ⊆ T' ∪ primes K R, Std K U (R' (.last n)) ∧
      ∀ {π : MatRep K.toSubgroup Unit κ} {k}, Nonzero A π U k → k (inK K (R' (.last n)).φ) = k γ := by
  obtain ⟨z, hz, new, hI, h1, r, hr, hφ⟩ := exists_new hH (Bundle.level hT R) (le.trans Set.subset_union_left) hγ
  refine ⟨_, h.append ⟨new, fun _ => hz⟩, Fin.append_left _ _, fun U hU => ?_⟩
  rw [show Fin.append R (fun _ : Fin 1 => z) (.last n) = z from Fin.append_right R (fun _ : Fin 1 => z) 0]
  refine ⟨⟨new.anti hU, hI, h1⟩, fun hh => ?_⟩
  rw [hφ, IsContCocycle.mul hh.mem, IsContCocycle.ramKer (cocycles_mono hU hh.mem) (Bundle.level hT R).stable hr, map_zero, add_zero]

theorem lineSelmerCocycles_map (P : Point A ρ S Z z c Q') (e : σ ↪ σ') (he : ∀ i, Q' (e i) = Q i) (J : Finset σ) :
    LineSelmerCocycles A ρ (S ∪ primes K Q') Z c Q' (J.map e) = LineSelmerCocycles A ρ (S ∪ primes K Q) Z c Q J := by
  refine le_antisymm (fun h hh => ⟨⟨?_, hh.1.2⟩, hh.2.1, fun w => gen_map e he J w ▸ hh.2.2 _⟩) fun h hh =>
    ⟨⟨cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨e i, by rw [he]⟩)) hh.1.1, hh.1.2⟩, hh.2.1, fun o => ?_⟩
  · refine Lines.lower hh.1.1 (fun g hg x => by simp [P.rep.unr g (inertiaOff_anti Set.subset_union_left hg)]) fun v hv hn => ?_
    obtain ⟨o, hv⟩ := Set.mem_iUnion.1 (hv.resolve_left fun h => hn (.inl h))
    have ho : ∀ i, e i ≠ o := fun i a => hn (.inr (Set.mem_iUnion.2 ⟨i, by rwa [← he, a]⟩))
    exact ⟨Q' o, P.new.deep o, not_mem_lev P.new he ho, hv, funext fun _ => by simpa [gen, ho] using hh.2.2 o⟩
  · by_cases! ho : ∃ i, e i = o
    · obtain ⟨i, rfl⟩ := ho
      rw [gen_map e he, hh.2.2]
    · simp [gen, ho, IsContCocycle.unr hh.1.1 _ (τ_mem_inertiaOff (P.new.deep o) (not_mem_lev P.new he ho))]

theorem triv_iff (P : Point A ρ S Z z c Q') (e : σ ↪ σ') (he : ∀ i, Q' (e i) = Q i) (J : Finset σ) :
    Triv A ρ S Z c Q J ↔ Triv A ρ S Z c Q' (J.map e) := by rw [Triv, Triv, lineSelmerCocycles_map P e he]

theorem Ok.point {n} {R : Fin n → _} (h : Ok T H R) (P : Point A ρ S Z z c Q) (le : S ⊆ T) (s : SahLemmaHypotheses ρ.lin H) : Point A ρ S Z z c R :=
  { P with new := h.1.anti le, line := h.line s }

theorem exists_triv (hH : IsDeepCoset T H 1) (hT : IsLevel K T') (le : T ⊆ T') (P : Point A ρ S Z z c Q) (hS : S ⊆ T') (s : SahLemmaHypotheses ρ.lin H)
    (s' : SahLemmaHypotheses (ρ.tate A).lin H) : ∃ (n : ℕ) (R : Fin n → Marked p), Ok T' H R ∧ Triv A ρ S Z c R .univ := by
  obtain ⟨n, R, ok⟩ : ∃ (n : ℕ) (R : Fin n → Marked p), Ok T' H R := ⟨0, ![], ⟨(·.elim0), (·.elim0), (·.elim0)⟩, (·.elim0)⟩
  induction hd : finrank κ (LineSelmerCocycles A ρ (S ∪ primes K R) Z c R .univ) using Nat.strong_induction_on generalizing n with | _ d ih
  by_cases t : Triv A ρ S Z c R .univ
  · exact ⟨n, R, ok, t⟩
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
  obtain ⟨R', ok', eR, new⟩ := ok.exists_succ A κ hH hT le hγ
  obtain ⟨std, val⟩ := new _ (Set.union_subset_union_left _ hS)
  have := Selmer.finite_cocycles P.complex (Bundle.level P.level R) (P.rep.mono Set.subset_union_left)
  have : FiniteDimensional κ (LineSelmerCocycles A ρ (S ∪ primes K R) Z c R .univ) :=
    Submodule.finiteDimensional_of_le (S₂ := ρ.cocycles A (S ∪ primes K R)) fun _ h => h.1.1
  refine ih _ ((Submodule.finrank_lt_finrank_of_lt (SetLike.lt_iff_le_and_exists.2 ⟨fun k hk => ?_, h, hh, fun a => g1 ?_⟩)).trans_eq hd) _ R' ok' rfl
  · have old : ∀ w, k (inK _ (gen R .univ w)) () = 0 := fun w => by simpa [gen, eR] using hk.2.2 w.castSucc
    have := recip _ std k ⟨⟨cocycles_mono (lev_succ eR fun _ => Fin.exists_castSucc_eq.2) hk.1.1, hk.1.2⟩, hk.2.1, old⟩
    rw [← lineSelmerCocycles_map (ok'.point P hS s) Fin.castSuccEmb eR]
    exact ⟨hk.1, hk.2.1, Fin.lastCases (by simpa [gen, val hb, g2] using this) (by simpa [gen, eR] using old)⟩
  · simpa [gen, val ⟨hh.1.1, ne⟩] using a.2.2 (.last n)

theorem num_ne_iff (P : Point A ρ S Z z c Q) {Δ} (h : IsGal A ρ (S ∪ primes K Q) Z z Δ) (J) : num Δ c Q J ≠ 0 ↔ Triv A ρ S Z c Q J := by
  obtain ⟨u, -, -, hu, -⟩ := P.indep
  refine (h.ne_zero_iff_selmer_trivial ⟨P.stable, P.level.finite.subset (Set.image_mono P.subset)⟩ P.mem (P.rep.mono Set.subset_union_left) P.reg
    (c := Sum.elim c fun w => .single (gen Q J w) 1) (D := Sum.elim (fun i => (u i).D) fun w => (Q w).w.D) (Sum.rec hu fun w =>
      ⟨fun g hg => Finset.mem_singleton.1 (Finsupp.support_single_subset hg) ▸ gen_loc (P.new.deep w) J, ?_⟩)).trans ?_ <;>
    simp only [Sum.forall, Sum.elim_inr, evalChainOnCocycle, val, Finsupp.linearCombination_single, one_smul]
  swap
  · exact (cobd_le P subset_rfl J ⟨1, rfl⟩).2.2 w
  · exact ⟨fun a k b => a k b.1 b.2, fun a k b c => a ⟨b, c⟩⟩

theorem exists_green (P : Point A ρ S Z z c Q) {Δ} (h : IsGal A ρ (S ∪ primes K Q) Z z Δ) (t : Triv A ρ S Z c Q J) :
    ∃ k : σ → _, (∀ j, k j ∈ ρ.selmerCocyclesTrivialOn A (S ∪ primes K Q) Z) ∧ (∀ j i, frm _ (c i) (k j) = 0) ∧
      (∀ j w, k j (inK _ (gen Q J w)) () = if w = j then 1 else 0) ∧ ∀ w o, w ≠ o →
        cross (num Δ c Q) J w o = num Δ c Q J ^ 2 * (k w (inK _ (gen Q ({o} \ J) o)) () * k o (inK _ (gen Q ({w} \ J) w)) ()) := by
  obtain ⟨b, hb, one, det⟩ := h.exists_basis (c := Sum.elim c fun w => .single (gen Q J w) 1) ((num_ne_iff P h J).2 t).isUnit
  let k j (g : K.toSubgroup) := b (.inr j) (z, g • z)
  have k1 : ∀ j w, k j (inK _ (gen Q J w)) () = if w = j then 1 else 0 := fun j w => by simpa [Matrix.one_apply] using one (.inr w) (.inr j)
  have k0 : ∀ j i, frm _ (c i) (k j) = 0 := fun j i => (one (.inl i) (.inr j)).trans (by simp)
  refine ⟨k, fun j => ?_, k0, k1, fun w o ne => ?_⟩
  · have s : IsSymbol A ρ.lin _ Z (b (.inr j)) := hb _
    have m : ∀ g : K.toSubgroup, g • z ∈ Z := fun g => P.stable g g.2 z P.mem
    refine ⟨show IsContCocycle A ρ.lin _ (k j) from { mul := fun x y => ?_, unr := s.unr z P.mem, cont := s.cont z P.mem },
      fun v hv => ⟨b (.inr j) (v, z), fun g hg => ?_⟩⟩
    · rw [← s.equiv, ← mul_smul, s.add _ P.mem _ (m _) _ (m _)]
    · rw [← s.equiv, show g • v = v from hg, ← s.add v hv z P.mem _ (m g), add_sub_cancel_left]
  let G : Matrix σ σ κ := fun w j => k j (inK _ (gen Q ({w} \ J) w)) ()
  have e : ∀ X, num Δ c Q X = num Δ c Q J * pluckerVector₂ (frame J G) (sel X) := fun X => by
    refine (det (Sum.elim c fun w => .single (gen Q X w) 1)).trans (congrArg _ ?_)
    have : ∀ (M : Matrix (ι ⊕ σ) (ι ⊕ σ) κ), (∀ i j, M (.inl i) j = (1 : Matrix (ι ⊕ σ) _ κ) (.inl i) j) → M.det = M.toBlocks₂₂.det := fun M e => by
      rw [← one_mul M.toBlocks₂₂.det, ← Matrix.det_one (n := ι), ← Matrix.det_fromBlocks_zero₁₂ _ M.toBlocks₂₁]
      congr 1; ext (i | i) (j | j) <;> simp [e, Matrix.one_apply, Matrix.toBlocks₂₁, Matrix.toBlocks₂₂]
    refine (this _ fun i j => one (.inl i) j).trans (congrArg Matrix.det ?_)
    ext i j
    have := k1 j i
    by_cases a : i ∈ J <;> by_cases a' : i ∈ X <;> simp only [gen, a, if_true, if_false, k] at this <;>
      simp [Matrix.toBlocks₂₂, frame, sel, G, k, gen, a, a', this, Matrix.one_apply]
  simp only [cross, e (J ∆ _), pluckerVector₂_frame_symmDiff, principalMinor_singleton]
  rw [principalMinor_eq_det_submatrix G ![w, o] (by simp [ne]) (by simp [eq_comm]), Matrix.det_fin_two]
  change _ = _ * (G o w * G w o)
  simp; ring

theorem exists_cross (hp : p ≠ 2) (P : Point A ρ S Z z c Q) (t : Triv A ρ S Z c Q J) (w : σ) (e : σ ↪ σ') (o : σ') (ho : ∀ i, e i ≠ o)
    (hs : ∀ a ≠ o, ∃ i, e i = a) : ∃ k k', Nonzero A ρ (S ∪ primes K Q) k ∧ Nonzero A (ρ.tate A) (S ∪ primes K Q) k' ∧
      ∀ (Q' : σ' → Marked p) Δ, Point A ρ S Z z c Q' → IsGal A ρ (S ∪ primes K Q') Z z Δ → (∀ i, Q' (e i) = Q i) →
        Std K (S ∪ primes K Q) (Q' o) → k' (inK K (Q' o).φ) () ≠ 0 →
        cross (num Δ c Q') (J.map e) (e w) o = num Δ c Q' (J.map e) ^ 2 * (k (inK K (Q' o).φ) () * k' (inK K (Q' o).φ) ()) := by
  obtain ⟨Δ₀, -, h₀⟩ := exists_plucker hp P.toDefect (P.rep.mono Set.subset_union_left) P.new
  obtain ⟨k, k1, k2, k3, -⟩ := exists_green (Δ := Δ₀) P (h₀ κ (.id A κ) fun w => by
    simp [P.line, P.rep.unr _ (τ_mem_inertiaOff (P.new.deep w) (P.new.not_mem w))]) t
  obtain ⟨b, hb, a, recip⟩ := exists_dual P J {w} (.inl (by simp))
  obtain ⟨d, d0, hd⟩ : ∃ d : κ, d ≠ 0 ∧ (a w ≠ 0 → d * a w = 1) :=
    (eq_or_ne (a w) 0).elim (fun h => ⟨1, by simp [h]⟩) fun h => ⟨(a w)⁻¹, by simp [h]⟩
  refine ⟨k w, d • b, ⟨(k1 w).1, fun h => by simpa [k3] using (cobd_le P subset_rfl J h).2.2 w⟩,
    ⟨Submodule.smul_mem _ _ hb.mem, mt (Submodule.smul_mem_iff _ d0).1 hb.ne⟩, fun Q' Δ P' hΔ he std ne => ?_⟩
  have t' := (triv_iff P' e he J).1 t
  obtain ⟨l, l1, l2, l3, l4⟩ := exists_green P' hΔ t'
  have e1 : l (e w) - k w ∈ LineSelmerCocycles A ρ (S ∪ primes K Q') Z c Q' (J.map e) := by
    refine ⟨sub_mem (l1 _) ⟨cocycles_mono (Set.union_subset_union_right _ (Set.iUnion_mono' fun i => ⟨e i, by rw [he]⟩)) (k1 w).1, (k1 w).2⟩,
      by simp [l2, k2], fun x => ?_⟩
    rw [Pi.sub_apply, Pi.sub_apply, l3]
    obtain rfl | hx := eq_or_ne x o
    · simp [gen, ho, (ho w).symm, IsContCocycle.unr (k1 w).1 _ (τ_mem_inertiaOff (P'.new.deep x) (std.new.not_mem 0))]
    · obtain ⟨i, rfl⟩ := hs x hx
      simp [gen_map e he, k3]
  replace e1 := sub_eq_zero.1 ((cobd_le P' subset_rfl ({o} \ J.map e) (t' e1)).2.2 o)
  have e2 := recip _ std (l o) ⟨⟨cocycles_mono (lev_succ he hs) (l1 o).1, (l1 o).2⟩, l2 o, fun i => by rw [← gen_map e he, l3, if_neg (ho i)]⟩
  rw [show l o (inK _ (Q' o).τ) () = 1 by simpa [gen, ho] using l3 o o, one_mul, Finset.sum_singleton] at e2
  simp only [Pi.smul_apply, smul_eq_mul, e2] at ne ⊢
  rw [l4 _ _ (ho w), e1, ← mul_assoc d, hd (left_ne_zero_of_mul (right_ne_zero_of_mul ne))]
  simp [gen, ho, he]

end ArtinSoluble.C.Gal.LineConditions
