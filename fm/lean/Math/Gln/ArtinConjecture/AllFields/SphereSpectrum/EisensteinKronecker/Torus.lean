import Gln.ArtinConjecture.AllFields.SphereSpectrum.EisensteinKronecker.RelativeExactness
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
noncomputable section
open Function
namespace ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
open ArtinSoluble.Z.K Kron
variable {V Δ N : Type} [AddCommGroup N] [AddCommGroup Δ] {n : ℕ}

theorem exists_notMem {ι : Type} [Fintype ι] {t : List ι} (h : t.length < Fintype.card ι) : ∃ i, i ∉ t := by
  classical
  simpa using Finset.exists_mem_notMem_of_card_lt_card (t.toFinset_card_le.trans_lt h)

theorem top_sub {z : List V → N} (cl : ∀ s, cob z s = 0) (B : AddSubgroup N) (x y : V) (f g : Fin n → V)
    (h₀ : ∀ t, (∀ v ∈ t, ∃ j, v = f j ∨ v = g j) → z t = 0) (h : ∀ i t, (∀ v ∈ t, (v = x ∨ v = y) ∨ ∃ j ≠ i, v = f j ∨ v = g j) → z t ∈ B) :
    z (y :: .ofFn g) - z (x :: .ofFn f) ∈ B := by
  have := cob_prism (Option.elim · x f) (Option.elim · y g) z (none :: .ofFn some)
  simp only [prism_zero fun t _ _ => cl t, sub_zero, List.map_cons, List.map_ofFn, comp_def, Option.elim_none, Option.elim_some] at this
  rw [← this]
  refine cob_mem fun t _ l => prism_mem fun r k _ => ?_
  obtain ⟨_ | i, m⟩ := exists_notMem (t := t) (by simp at l ⊢; omega)
  · rw [h₀ r fun v a => ?_]; exact zero_mem _
    obtain ⟨_ | j, b, e⟩ := k v a
    exacts [(m b).elim, ⟨j, e⟩]
  · refine h i r fun v a => ?_
    obtain ⟨_ | j, b, e⟩ := k v a
    exacts [.inl e, .inr ⟨j, fun e => m (e ▸ b), e⟩]

theorem torus_cob {b : List Δ → N} (t : Fin n → Δ) (nil : b [] = 0) (inv : ∀ i s, b (List.map (t i + ·) s) = b s) : kuhn (cob b) (fun T => ∑ i ∈ T, t i) = 0 := by
  cases n with
  | zero => simp [kuhn_point, cob_cons, nil]
  | succ n =>
    rw [kuhn_cob]
    refine Finset.sum_eq_zero fun i _ => ?_
    have (T : Finset (Fin n)) : i ∉ T.image i.succAbove := by simp
    simp only [Finset.sum_insert (this _)]
    rw [← kuhn_map _ (t i + ·) b]; simp [inv]

def dd : List Δ → (Δ → N) →+ N
  | [] => Pi.evalAddMonoidHom _ 0
  | t :: l => (dd l).comp (.mk' (fun F x => F x - F (t + x)) fun _ _ => funext fun _ => add_sub_add_comm _ _ _ _)

theorem iteratedDifference_cons₃ (t l) (F : Δ → N) : dd (t :: l) F = dd l fun x => F x - F (t + x) := rfl

theorem iteratedDifference_eq_zero {t l} {F : Δ → N} (m : t ∈ l) (h : ∀ x, F (t + x) = F x) : dd l F = 0 := by
  induction m generalizing F with
  | head => simp only [iteratedDifference_cons₃, h, sub_self]; exact map_zero _
  | tail u _ ih => rw [iteratedDifference_cons₃]; exact ih fun x => by rw [h, add_left_comm, h]

theorem iteratedDifference_eq_sum_powerset {ι : Type} [DecidableEq ι] (t : ι → Δ) {l : List ι} (h : l.Nodup) (F : Δ → N) :
    dd (l.map t) F = ∑ T ∈ l.toFinset.powerset, (-1 : ℤ) ^ T.card • F (∑ i ∈ T, t i) := by
  induction l generalizing F with
  | nil => simp [dd]
  | cons i l ih =>
    have n : i ∉ l.toFinset := by simpa using h.notMem
    rw [List.map_cons, iteratedDifference_cons₃, ih h.of_cons, List.toFinset_cons, Finset.sum_powerset_insert n, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun T m => ?_
    simp [Finset.notMem_of_mem_powerset_of_notMem m n, pow_succ, sub_eq_add_neg]

theorem iteratedDifference_top_eq_zero {z : List (Δ × Option (Fin n)) → N} (t : Fin n → Δ) (cl : ∀ s, cob z s = 0) (ze : ∀ s, (∀ x ∈ s, x.2 ≠ none) → z s = 0)
    (inv : ∀ i s, (∀ x ∈ s, x.2 ≠ some i) → z (List.map (Prod.map (t i + ·) id) s) = z s) (h : kuhn z (fun T => (∑ i ∈ T, t i, none)) = 0) :
    dd (.ofFn t) (fun x => z ((x, none) :: .ofFn (x, some ·))) = 0 := by
  induction n with
  | zero => simpa [dd, kuhn_point] using h
  | succ n ih =>
    let P := prism id (Prod.map (t 0 + ·) id) z
    have lb {w : Option (Fin (n + 1))} {s r : List (Δ × _)} (a : ∀ x ∈ s, x.2 ≠ w) (b : ∀ v ∈ r, ∃ x ∈ s, v = id x ∨ v = Prod.map (t 0 + ·) id x) :
        ∀ x ∈ r, x.2 ≠ w := fun v m => by obtain ⟨x, k, e | e⟩ := b v m <;> rw [e] <;> exact a x k
    have dP (s : _) : cob P s = z (s.map (Prod.map (t 0 + ·) id)) - z s := by rw [cob_prism, prism_zero fun t _ _ => cl t]; simp
    have zP (s : _) (a : ∀ x ∈ s, x.2 ≠ none) : P s = 0 := prism_zero fun r b _ => ze r (lb a b)
    have iP (i s) (a : ∀ x ∈ s, x.2 ≠ some i) : P (List.map (Prod.map (t i + ·) id) s) = P s :=
      (prism_nat (e := id) (e' := Prod.map (t 0 + ·) id) (g := Prod.map (t i + ·) id) (by simp) (by simp [add_left_comm]) z s).trans
        (prism_congr fun r b _ => inv i r (lb a b))
    let u : Δ × Option (Fin n) → Δ × Option (Fin (n + 1)) := Prod.map id (Option.map Fin.succ)
    have := ih (z := fun s => P (s.map u)) (t ·.succ)
      (fun s => by rw [← cob_map, dP, inv _ _ (List.forall_mem_map.2 (by simp [u])), sub_self])
      (fun s a => zP _ (List.forall_mem_map.2 (by simpa [u] using a)))
      (fun i s a => by rw [← iP i.succ (s.map u) (List.forall_mem_map.2 (by simpa [u] using a)), List.map_map, List.map_map]; rfl)
      (by rw [kuhn_map, ← h]; exact (kuhn_succ _ _ _ _ (by simp [u]) (by simp [u])).symm)
    have e (x : Δ) : z ((x, none) :: .ofFn (x, some ·)) - z ((t 0 + x, none) :: .ofFn (t 0 + x, some ·)) = P (((x, none) :: .ofFn (x, some ·)).map u) -
        cob (fun (r : List (Fin n)) x => P ((x, none) :: (x, some 0) :: r.map (x, some ·.succ))) (.ofFn id) x := by
      have := dP ((x, none) :: .ofFn (x, some ·))
      rw [List.map_cons, List.map_ofFn, cob_cons, zP _ (List.forall_mem_ofFn_iff.2 (by simp)), zero_sub, neg_eq_iff_eq_neg, neg_sub] at this
      refine this.symm.trans ?_
      rw [List.ofFn_succ, cob_cons, cob_apply, ← cob_map (fun i : Fin n => (x, some i.succ)) fun r => P ((x, none) :: (x, some 0) :: r)]
      simp only [List.map_cons, List.map_ofFn]; rfl
    rw [List.ofFn_succ, iteratedDifference_cons₃]
    simp only [e]
    rw [← Pi.sub_def, map_sub, this, map_cob, zero_sub, neg_eq_zero]
    refine cob_mem (S := (⊥ : AddSubgroup N)) fun r _ l => ?_
    obtain ⟨i, m⟩ := exists_notMem (t := r) (by simp at l ⊢; omega)
    refine iteratedDifference_eq_zero (List.mem_ofFn.2 ⟨i, rfl⟩) fun x => .trans (by simp [comp_def]) (iP i.succ _ ?_)
    simp only [List.forall_mem_cons, List.forall_mem_map]
    exact ⟨by simp, by simpa using i.succ_ne_zero.symm, fun j k => by simpa using ne_of_mem_of_not_mem k m⟩

variable {k G W M : Type} [CommRing k] [Group G] [Module k N] [AddCommGroup M] [Module k M] {B : Set W → Submodule k N}

theorem link_at (mo : Monotone B) {z : List (G × Option W) → N} (mem : ∀ s, s.length = n + 1 → z s ∈ opt ⊥ B (lab s)) (cl : ∀ s, s.length = n + 2 → cob z s = 0)
    (h : ∀ y : List (G × W) → N, (∀ s, y s ∈ B (lab s)) → (∀ s, cob y s = 0) → (∀ s, s.length = n → y s = z ((1, none) :: s.map (Prod.map id some))) →
      IsCob (fun s => (B (lab s)).toAddSubgroup) ⊥ n y) : IsCob (fun s => (opt ⊥ B (lab s)).toAddSubgroup) ⊥ (n + 1) z := by
  let z' (s : List _) := if s.length = n + 1 then z s else 0
  have m (s : _) : z' s ∈ opt ⊥ B (lab s) := by simp only [z']; split_ifs with l; exacts [mem s l, zero_mem _]
  have c : cob z' = 0 := funext fun s => by
    by_cases l : s.length = n + 2
    exacts [(cob_congr fun t _ _ => if_pos (by omega)).trans (cl s l), cob_mem (S := (⊥ : AddSubgroup N)) fun t _ _ => if_neg (by omega)]
  obtain ⟨b, hb, e⟩ := h (fun s => z' ((1, none) :: s.map (Prod.map id some)))
    (fun s => by simpa [labels_map_prodMap, (Option.some_injective W).preimage_image] using m ((1, none) :: s.map (Prod.map id some)))
    (fun s => by simpa [cob_link c, labels_map_prodMap] using m (s.map (Prod.map id some))) fun s l => if_pos (by simpa)
  obtain ⟨w, mw, e⟩ := link mo m c (b := fun s => if s.length + 1 = n then b s else 0) (fun s => by split_ifs with l; exacts [hb s l, zero_mem _]) fun s => by
    by_cases l : s.length = n
    · rw [cob_congr (c' := b) fun t _ _ => if_pos (by omega)]; exact e s l
    · exact sub_mem (if_neg (by simpa)) (cob_mem fun t _ _ => if_neg (by omega))
  exact ⟨w, fun s _ => mw s, fun s l => by simp [e, z', l]⟩

theorem CarrierData.Tot.exists_prim {X : CarrierData k G (Option W) M N} {z} (t : X.Tot ⊤ z) (e : X.car = opt ⊥ B) (mo : Monotone B)
    (ex : ∀ r < n, ExactAt (fun s : List (G × W) => (B (lab s) : Set N)) (fun _ => {0}) r) {m}
    (h : IsCob (fun s => (opt ⊥ B (lab s)).toAddSubgroup) ⊥ (n + 1) (z · m)) : ∃ b : List _ → N, b [] = 0 ∧ (∀ s, b s ∈ X.car (lab s)) ∧
      (∀ γ, X.ρ γ m = m → ∀ s, b (List.map (X.mv γ) s) = X.σ γ (b s)) ∧ ∀ s, s.length = n + 1 → z s m = cob b s := by
  let Γ : Subgroup G := ⟨⟨⟨{γ | X.ρ γ m = m}, by simp +contextual⟩, by simp⟩, fun {γ} h => (congrArg _ (Eq.symm h)).trans (X.ρ.inv_self_apply γ m)⟩
  let : MulAction Γ (G × Option W) := { smul γ := X.mv γ, one_smul := congrFun X.mv_one, mul_smul _ _ _ := (X.mv_mv _ _ _).symm }
  obtain ⟨b, eq, nil, mem, k⟩ := h.exists_equivariant (ρ := X.σ.comp Γ.subtype) (fun γ i h => Subtype.ext (mul_eq_right.1 (congrArg Prod.fst h)))
    ⟨by simp [opt], e ▸ fun _ _ l => X.mono (labels_mono l), e ▸ fun γ s => X.map_mem γ (Set.mapsTo_iff_image_subset.2 (X.labels_map_mv_eq_image γ s).ge)⟩
    ⟨by simp, by simp, by simp⟩ (fun _ => bot_le) n.succ_ne_zero (fun r l c mem cl => by
      cases r with
      | zero => exact ⟨0, by simp, by simpa [opt] using mem⟩
      | succ r => exact link_at mo mem cl fun y a b _ => ex r (by omega) y (fun s _ => a s) fun s _ => b s)
    fun γ s _ => sub_eq_zero.2 (congrFun (equivariant_iff.1 (fun (γ : Γ) s => (congrArg _ (Eq.symm γ.2)).trans (t.inv γ s m)) γ) s)
  refine ⟨fun s => if s.length = n then b s else 0, by simp [nil], fun s => ?_, fun γ h s => ?_, fun s l =>
    (sub_eq_zero.1 (k s l)).trans (cob_congr fun t _ _ => (if_pos (by omega)).symm)⟩ <;> simp only [List.length_map] <;> split_ifs with l
  exacts [e ▸ mem s (by omega), zero_mem _, eq ⟨γ, h⟩ s, (_root_.map_zero _).symm]

end ArtinAllFields.SphereSpectrum.EisensteinKronecker₂
