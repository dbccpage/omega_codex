import Gln.GaussianModel.ArthurParameters.AmbientVariety.Zip.BruhatDecomposition

noncomputable section

namespace ArthurParameters.Ambient.Zip

open Matrix Finset Module

variable {N : ℕ} {R S : Type} [CommRing R] [CommRing S] {A A' J J' C : Finset (Fin N)} {U U' h Φ : GL (Fin N) R}

def cut (C : Finset (Fin N)) (b : Bool) (J : Finset (Fin N)) : Finset (Fin N) := bif b then J ∪ C else J ∩ C

@[simp] theorem cut_true : cut C true J = J ∪ C := rfl

@[simp] theorem cut_false : cut C false J = J ∩ C := rfl

def place (C : Finset (Fin N)) (i : Fin N) : ℕ := if i ∈ C then i else N + i

theorem place_injective (C : Finset (Fin N)) : Function.Injective (place C) := fun a b => by unfold place; grind

def Lower (C A : Finset (Fin N)) : Prop := ∀ a b, place C a ≤ place C b → b ∈ A → a ∈ A

theorem lower_self : Lower C C := fun a b => by unfold place; grind

theorem Lower.chain (a : Lower C A) (b : Lower C A') : A ⊆ A' ∨ A' ⊆ A := by
  by_contra! n
  obtain ⟨⟨i, m, n⟩, j, m', n'⟩ := n.imp not_subset.1 not_subset.1
  exact (le_total ..).elim (n <| b i j · m') (n' <| a j i · m)

theorem Lower.subset (a : Lower C A) (b : Lower C A') (l : #A ≤ #A') : A ⊆ A' := (a.chain b).elim id (eq_of_subset_of_card_le · l |>.ge)

def Std (C J : Finset (Fin N)) : Prop := ∀ a b, a ≤ b → (a ∈ C ↔ b ∈ C) → b ∈ J → a ∈ J

theorem Std.compl (s : Std C J) : Std Cᶜ J := fun a b l e => s a b l (by simpa [not_iff_not] using e)

theorem Std.lower (s : Std C J) (c : Bool) : Lower C (cut C c J) := fun a b => by
  have := s a b; unfold place; cases c <;> simp <;> grind

structure Weak (C : Finset (Fin N)) (U : GL (Fin N) R) (A J : Finset (Fin N)) : Prop where
  card : #J = #A
  upper : Sends U.1 A (J ∪ C)
  lower : Sends U⁻¹.1 (J ∩ C) A

structure Meets (C : Finset (Fin N)) (U : GL (Fin N) R) (A J : Finset (Fin N)) : Prop extends Weak C U A J where
  ne : signedMinor U.1 J A ≠ 0
  std : Std C J

theorem Sends.weak (s : Sends U.1 A J) (e : #J = #A) : Weak C U A J :=
  ⟨e, s.mono subset_rfl subset_union_left, (s.inv e.symm).mono inter_subset_left subset_rfl⟩

theorem Sends.minor_ne_zero_of_sends [Nontrivial R] (s : Sends U.1 A J) (e : #J = #A) : signedMinor U.1 J A ≠ 0 := by
  rw [signedMinor, dite_eq_left e]
  refine (isUnit_det_of_left_inverse (B := (block U⁻¹.1 A J).submatrix (equivOfCardEq e) id) ?_).ne_zero
  rw [← submatrix_mul _ _ _ _ _ Function.bijective_id, s.block_inv]; simp

@[simp] theorem inv_mulVec (U : GL (Fin N) R) (v) : U⁻¹.1 *ᵥ U.1 *ᵥ v = v := by rw [mulVec_mulVec, U.inv_mul, one_mulVec]

@[simp] theorem mulVec_inv (U : GL (Fin N) R) (v) : U.1 *ᵥ U⁻¹.1 *ᵥ v = v := inv_mulVec U⁻¹ v

namespace Weak

theorem map (w : Weak C U A J) (f : R →+* S) : Weak C (.map f U) A J := ⟨w.card, w.upper.map f, w.lower.map f⟩

theorem mul_right (w : Weak C U A J) (s : Sends Φ.1 A A) : Weak C (U * Φ) A J := ⟨w.card, w.upper.mul s, s.inv.mul w.lower⟩

theorem mul_left (w : Weak C U A J) (s : ∀ b, Sends h.1 (cut C b J) (cut C b J)) : Weak C (h * U) A J :=
  ⟨w.card, (s true).mul w.upper, w.lower.mul (s false).inv⟩

variable [IsDomain R]

theorem ne_iff (w : Weak C U A J) : signedMinor U.1 J A ≠ 0 ↔ ∀ v, Within A (U⁻¹.1 *ᵥ v) → Within C v → Within (J ∩ C) v := by
  rw [minor_ne_zero_iff w.card]
  refine ⟨fun k v a c i n => ?_, fun k v a z => ?_⟩
  · have := k (U⁻¹.1 *ᵥ (v - fun i => if i ∈ J ∩ C then v i else 0))
      (fun i n => by rw [mulVec_sub, Pi.sub_apply, a i n, w.lower.mulVec (fun _ n => ite_eq_right n) i n, sub_self])
      fun i m => by rw [mulVec_inv]; by_cases e : i ∈ C <;> simp [m, e, c i]
    have := congr((U.1 *ᵥ $this) i)
    rw [mulVec_inv, Pi.sub_apply, ite_eq_right n] at this; simpa
  · have := k (U.1 *ᵥ v) (by rwa [inv_mulVec]) fun i n => by
      by_cases m : i ∈ J; exacts [z i m, w.upper.mulVec a i (by simp [m, n])]
    rw [← inv_mulVec U v, show U.1 *ᵥ v = 0 from funext fun i => by by_cases m : i ∈ J; exacts [z i m, this i (by simp [m])], mulVec_zero]

theorem ne_mul (w : Weak C U A J) (s : ∀ b, Sends h.1 (cut C b J) (cut C b J)) (c : Sends h.1 C C) (n : signedMinor U.1 J A ≠ 0) :
    signedMinor (h * U).1 J A ≠ 0 := (w.mul_left s).ne_iff.2 fun v a b =>
  mulVec_inv h v ▸ (s false).mulVec (w.ne_iff.1 n _ (by rw [mulVec_mulVec]; exact a) (c.inv.mulVec b))

end Weak

namespace Meets

variable [IsDomain R]

theorem mul_right (m : Meets C U A J) (s : Sends Φ.1 A A) : Meets C (U * Φ) A J :=
  ⟨m.toWeak.mul_right s, s.minor_mul_eq_minor_mul_principalMinor.trans_ne (mul_ne_zero m.ne s.isUnit.ne_zero), m.std⟩

theorem sends (m : Meets C U A J) (m' : Meets C U' A' J') (e : U' * Φ = h * U) (c : Sends h.1 C C) (a : Sends Φ.1 A A') :
    ∀ b, Sends h.1 (cut C b J) (cut C b J')
  | true => fun i n j k => by
    have nc : i ∉ C := (n <| mem_union_right _ ·)
    obtain k | k := mem_union.1 k
    swap; exact c i nc j k
    obtain ⟨v, w, s⟩ := exists_solution U.1 m.card (Pi.single j 1)
    have z := c.mulVec (v := U.1 *ᵥ v - signedMinor U.1 J A • Pi.single j 1) (fun i n => by
      by_cases l : i ∈ J
      exacts [sub_eq_zero.2 (s i l), by simp [m.upper.mulVec w i (by simp [l, n]), within_single k i l]]) i nc
    rw [mulVec_sub, mulVec_mulVec, ← Units.val_mul, ← e, Pi.sub_apply, Units.val_mul, (m'.upper.mul a).mulVec w i n] at z
    simpa [mulVec_smul, m.ne] using z
  | false => sends_iff.2 fun v w => m'.ne_iff.1 m'.ne _ (by
    rw [mulVec_mulVec, ← Units.val_mul, show U'⁻¹ * h = Φ * U⁻¹ by rw [eq_mul_inv_of_mul_eq e]; group]
    exact (a.mul m.lower).mulVec w) ((c.mono inter_subset_right subset_rfl).mulVec w)

theorem subset (m : Meets C U A J) (m' : Meets C U' A' J') (e : U' * Φ = h * U) (c : Sends h.1 C C) (a : Sends Φ.1 A A') : J ⊆ J' := by
  have k (b) := (m.std.lower b).subset (m'.std.lower b) (m.sends m' e c a b).card_le
  intro i; have a := @k true i; have b := @k false i; simp only [cut_true, cut_false, mem_union, mem_inter] at a b; clear * - a b; tauto

theorem mono (m : Meets C U A J) (m' : Meets C U A' J') (l : A ⊆ A') : J ⊆ J' :=
  m.subset m' (h := 1) (Φ := 1) (by simp) (sends_one subset_rfl) (sends_one l)

end Meets

variable {K : Type} [Field K] {g : GL (Fin N) K} {V : Submodule K (Fin N → K)}

def Spans (g : GL (Fin N) K) (A : Finset (Fin N)) (V : Submodule K (Fin N → K)) : Prop := ∀ v, g.1 *ᵥ v ∈ V ↔ Within A v

theorem spans_comap (g : GL (Fin N) K) (A : Finset (Fin N)) : Spans g A ((Pi.spanSubset K (A : Set (Fin N))).comap g⁻¹.1.mulVecLin) := fun v => by
  rw [Submodule.mem_comap, mulVecLin_apply, inv_mulVec, Pi.mem_spanSubset_iff]; rfl

theorem Spans.finrank (s : Spans g A V) : finrank K V = #A := by
  have : V = (Pi.spanSubset K (A : Set (Fin N))).map g.1.mulVecLin :=
    le_antisymm (fun v m => ⟨_, Pi.mem_spanSubset_iff.2 ((s _).1 ((mulVec_inv g v).symm ▸ m)), mulVec_inv g v⟩)
      (Submodule.map_le_iff_le_comap.2 fun v m => (s v).2 (Pi.mem_spanSubset_iff.1 m))
  rw [this, ← (Submodule.equivMapOfInjective g.1.mulVecLin (mulVec_injective_of_isUnit g.isUnit) _).finrank_eq]; simp

variable (R) [IsDomain R] [ValuationRing R]

theorem exists_frame [Algebra R K] [IsFractionRing R K] (C : Finset (Fin N)) {𝒞 : Set (Submodule K (Fin N → K))}
    (chain : ∀ V ∈ 𝒞, ∀ W ∈ 𝒞, V ≤ W ∨ W ≤ V) : ∃ g : GL (Fin N) R, ∀ V ∈ 𝒞, ∃ A, Lower C A ∧ Spans (.map (algebraMap R K) g) A V := by
  let seg (n : ℕ) : Finset (Fin N) := {i | place C i < n}
  let f : GL (Fin N) R →* GL (Fin N) K := GeneralLinearGroup.map (algebraMap R K)
  have all {g : GL (Fin N) K} {V : Submodule K (Fin N → K)} {n v} (h : ∀ i, place C i < n → g.1 *ᵥ Pi.single i 1 ∈ V) (w : Within (seg n) v) :
      g.1 *ᵥ v ∈ V := by
    rw [pi_eq_sum_univ' v, mulVec_sum]
    refine sum_mem fun i _ => ?_
    by_cases l : place C i < n
    exacts [by rw [mulVec_smul]; exact V.smul_mem _ (h i l), by simp [w i (by simpa [seg] using l)]]
  suffices ∀ n, ∃ g, ∀ V ∈ 𝒞, (∃ m ≤ n, Spans (f g) (seg m) V) ∨ ∀ i, place C i < n → (f g).1 *ᵥ Pi.single i 1 ∈ V by
    have low (m) : Lower C (seg m) := fun a b l => by simp [seg]; omega
    refine (this (2 * N)).imp fun g h V m => (h V m).elim (fun ⟨m, _, s⟩ => ⟨_, low m, s⟩) fun k => ⟨_, low (2 * N), fun v => ⟨fun _ i n => ?_, all k⟩⟩
    simp [seg, place] at n; grind
  intro n
  induction n with
  | zero => exact ⟨1, by simp⟩
  | succ n ih =>
  obtain ⟨g, ih⟩ := ih
  by_cases ex : ∃ j, place C j = n
  swap; exact ⟨g, fun V m => (ih V m).imp (.imp fun _ => .imp_left Nat.le_succ_of_le) fun h i l => h i (by grind)⟩
  obtain ⟨j, rfl⟩ := ex
  by_cases ex : ∃ V ∈ 𝒞, ¬∃ m ≤ place C j, Spans (f g) (seg m) V
  swap; exact ⟨g, fun V m => .inl ((by_contra (ex ⟨V, m, ·⟩)).imp fun _ => .imp_left Nat.le_succ_of_le)⟩
  obtain ⟨V, ⟨mem, no⟩, min⟩ := exists_minimal_of_wellFoundedLT _ ex
  have col := (ih V mem).resolve_left no
  obtain ⟨u, mu, z, i, ne⟩ : ∃ u, (f g).1 *ᵥ u ∈ V ∧ (∀ i, place C i < place C j → u i = 0) ∧ ∃ i, u i ≠ 0 := by
    refine by_contra fun h => no ⟨_, le_rfl, fun v => ⟨fun m i n => by_contra fun ne => ?_, all col⟩⟩
    refine h ⟨v - fun i => if i ∈ seg (place C j) then v i else 0, ?_, by simp +contextual [seg], i, by simpa [n]⟩
    rw [mulVec_sub]; exact sub_mem m (all col fun _ n => ite_eq_right n)
  obtain ⟨a, -, max⟩ := exists_max_image univ (ValuationRing.valuation R K <| u ·) ⟨i, mem_univ _⟩
  replace ne : u a ≠ 0 := fun e => ne (by simpa [e] using max i (mem_univ _))
  choose w e using fun i => (ValuationRing.mem_integer_iff R K (u i / u a)).1 <| by
    rw [Valuation.mem_integer_iff, map_div₀]; exact div_le_one_of_le₀ (max i (mem_univ _)) zero_le
  have one : w a = 1 := IsFractionRing.injective R K (by simp [e, ne])
  let g' : GL (Fin N) R := .mk'' ((updateCol 1 a w).submatrix id (Equiv.swap a j)) <| by
    rw [det_permute', ← cramer_apply, cramer_one]; simpa [one, -Equiv.Perm.sign_swap'] using (Units.isUnit _).map (Int.castRingHom R)
  have entry (b c) : f g' b c = algebraMap R K (updateCol 1 a w b (Equiv.swap a j c)) := rfl
  have fix {m} (l : m ≤ place C j) : Sends (f g').1 (seg m) (seg m) := fun b n c k => by
    simp only [seg, mem_filter_univ] at n k
    have : c ≠ a := fun e => ne (e ▸ z c (by omega))
    rw [entry, Equiv.swap_apply_of_ne_of_ne this (by grind), updateCol_ne this, one_apply_ne (by grind), map_zero]
  refine ⟨g * g', fun W m => ?_⟩
  simp only [Spans, map_mul, Units.val_mul, ← mulVec_mulVec]
  by_cases ex : ∃ m ≤ place C j, Spans (f g) (seg m) W
  · obtain ⟨m, l, s⟩ := ex
    exact .inl ⟨m, by omega, fun v => (s _).trans ⟨fun w => inv_mulVec (f g') v ▸ (fix l).inv.mulVec w, (fix l).mulVec⟩⟩
  refine .inr fun i l => (chain V mem W m).elim id (min ⟨m, ex⟩) ?_
  obtain l | l := Nat.lt_succ_iff_lt_or_eq.1 l
  · exact all col ((fix le_rfl).mulVec (within_single (by simpa [seg])))
  · convert V.smul_mem (u a)⁻¹ mu using 1
    rw [← mulVec_smul, place_injective C l]; congr 1; ext b
    rw [mulVec_single_one, col_apply, entry]; simp [e, inv_mul_eq_div]

variable {R}

theorem exists_meets (C D : Finset (Fin N)) (U : GL (Fin N) R) :
    ∃ h : GL (Fin N) R, Sends h.1 C C ∧ ∀ A, Lower D A → ∃ J, Meets C (h * U) A J := by
  let K := FractionRing R
  let f : GL (Fin N) R →* GL (Fin N) K := GeneralLinearGroup.map (algebraMap R K)
  have inj := IsFractionRing.injective R K
  choose V sV using fun A => (⟨_, spans_comap (f U) A⟩ : ∃ V, Spans (f U) A V)
  obtain ⟨H, sH⟩ : ∃ H, Spans (1 : GL (Fin N) K) C H := ⟨_, spans_comap 1 C⟩
  have mH (v) : v ∈ H ↔ Within C v := by simpa using sH v
  have mV (A v) : v ∈ V A ↔ Within A ((f U)⁻¹.1 *ᵥ v) := by rw [← sV, mulVec_inv]
  have mono {A B} (l : A ⊆ B) : V A ≤ V B := fun v m => (mV ..).2 fun i n => (mV ..).1 m i (n <| l ·)
  obtain ⟨g, k⟩ := exists_frame R C (𝒞 := {W | W = H ∨ ∃ A, Lower D A ∧ (W = V A ⊓ H ∨ W = V A ⊔ H)}) <| by
    rintro _ (rfl | ⟨A, a, rfl | rfl⟩) _ (rfl | ⟨B, b, rfl | rfl⟩) <;> first
      | (simp; done)
      | (obtain l | l := (a.chain b).imp mono mono <;> first | (left; order) | (right; order))
  obtain ⟨C', c, sC⟩ := k H (.inl rfl)
  obtain rfl : C = C' := have e := sH.finrank.symm.trans sC.finrank; (lower_self.subset c e.le).antisymm (c.subset lower_self e.ge)
  refine ⟨g⁻¹, (Sends.of_map (sends_iff.2 fun v w => (mH _).1 ((sC v).2 w)) inj).inv, fun A a => ?_⟩
  obtain ⟨W, w, sW⟩ := k _ (.inr ⟨A, a, .inl rfl⟩)
  obtain ⟨Y, y, sY⟩ := k _ (.inr ⟨A, a, .inr rfl⟩)
  have l : W ⊆ C := w.subset c (sW.finrank ▸ sC.finrank ▸ Submodule.finrank_mono inf_le_right)
  have l' : C ⊆ Y := c.subset y (sY.finrank ▸ sC.finrank ▸ Submodule.finrank_mono le_sup_right)
  obtain ⟨J, rfl, rfl⟩ : ∃ J, J ∩ C = W ∧ J ∪ C = Y := ⟨W ∪ Y \ C, by clear * - l l'; grind, by clear * - l l'; grind⟩
  have dim := Submodule.finrank_sup_add_finrank_inf_eq (V A) H
  rw [sW.finrank, sY.finrank, sH.finrank, (sV A).finrank, card_union_add_card_inter] at dim
  have weak : Weak C ((f g)⁻¹ * f U) A J := by
    refine ⟨by omega, sends_iff.2 fun v w => (sY _).1 (Submodule.mem_sup_left ?_), sends_iff.2 fun v w => ?_⟩
    · rwa [Units.val_mul, ← mulVec_mulVec, mulVec_inv, sV]
    · exact mulVec_mulVec v (f U)⁻¹.1 (f g).1 ▸ (mV ..).1 ((sW v).2 w).1
  have ne := weak.ne_iff.2 fun v a c => (sW v).1 ⟨(mV ..).2 (by rw [mulVec_mulVec]; exact a), (sC v).2 c⟩
  rw [← map_inv, ← map_mul] at weak ne
  refine ⟨J, ⟨weak.card, weak.upper.of_map inj, weak.lower.of_map inj⟩, fun z => ne ((minor_map₂ _).trans (z ▸ map_zero _)), fun a b => ?_⟩
  have w := w a b; have y := y a b; clear * - w y; unfold place at *; grind

end ArthurParameters.Ambient.Zip
