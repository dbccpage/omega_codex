import Gln.AutomorphicForms.UnramifiedPlaces.PotentialAutomorphy.BasedRings.LatticeTheoremDefs

open Filter Topology
open scoped Classical ComplexConjugate

noncomputable section
namespace UnramifiedPlaces.PotentialAutomorphy
namespace GenericMap

def pairwiseSums₂ {T : Type} [AddCommGroup T] (w w' : Multiset T) : Multiset T := w.bind fun κ => w'.map (κ + ·)

theorem mon_add' {n : ℕ} {α : Fin n → ℂ} (hα : ∀ l, ‖α l‖ = 1) (κ κ' : Fin n → ℤ) : mon α (κ + κ') = mon α κ * mon α κ' := by
  unfold mon
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun l _ => zpow_add₀ ?_ _ _
  intro h
  have := hα l
  rw [h] at this
  simp at this

theorem mon_neg' {n : ℕ} {α : Fin n → ℂ} (hα : ∀ l, ‖α l‖ = 1) (κ : Fin n → ℤ) : mon α (-κ) = conj (mon α κ) := by
  unfold mon
  rw [map_prod]
  refine Finset.prod_congr rfl fun l _ => ?_
  rw [map_zpow₀, ← Complex.inv_eq_conj (hα l), Pi.neg_apply, zpow_neg, inv_zpow]

theorem mon_zero' {n : ℕ} (α : Fin n → ℂ) : mon α 0 = 1 := by simp [mon]

theorem mon_single' {n : ℕ} (α : Fin n → ℂ) (l : Fin n) : mon α (Pi.single l 1) = α l := by
  unfold mon
  rw [Finset.prod_eq_single l]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem map_mon_pairwiseSums {n : ℕ} {α : Fin n → ℂ} (hα : ∀ l, ‖α l‖ = 1) (w w' : Multiset (Fin n → ℤ)) :
    (pairwiseSums₂ w w').map (mon α) = tens (w.map (mon α)) (w'.map (mon α)) := by
  unfold pairwiseSums₂ tens
  rw [Multiset.map_bind, Multiset.bind_map]
  refine Multiset.bind_congr fun κ _ => ?_
  rw [Multiset.map_map, Multiset.map_map]
  exact Multiset.map_congr rfl fun κ' _ => mon_add' hα κ κ'

theorem exists_le_map {T U : Type} (f : T → U) (w : Multiset T) (s : Multiset U) (h : s ≤ w.map f) : ∃ w' ≤ w, w'.map f = s := by
  induction s using Multiset.induction_on generalizing w with
  | empty => exact ⟨0, Multiset.zero_le _, rfl⟩
  | cons y s ih =>
    obtain ⟨κ, hκ, rfl⟩ := Multiset.mem_map.1 (Multiset.mem_of_le h (Multiset.mem_cons_self y s))
    obtain ⟨w, rfl⟩ := Multiset.exists_cons_of_mem hκ
    rw [Multiset.map_cons, Multiset.cons_le_cons_iff] at h
    obtain ⟨w', h1, h2⟩ := ih w h
    exact ⟨κ ::ₘ w', Multiset.cons_le_cons _ h1, by rw [Multiset.map_cons, h2]⟩

theorem exists_enum {n : ℕ} (a : Multiset ℂ) (h : a.card = n) : ∃ α : Fin n → ℂ, Finset.univ.val.map α = a := by
  induction a using Quotient.inductionOn with
  | _ l =>
    have hl : l.length = n := h
    subst hl
    refine ⟨l.get, ?_⟩
    rw [Fin.univ_val_map, List.ofFn_get]
    rfl

theorem eq_of_map_injOn {T U : Type} [Nonempty T] (f : T → U) (w w' : Multiset T) (hf : Set.InjOn f {κ | κ ∈ w + w'})
    (h : w.map f = w'.map f) : w = w' := by
  have key : ∀ s : Multiset T, (∀ κ ∈ s, κ ∈ w + w') → (s.map f).map (Function.invFunOn f {κ | κ ∈ w + w'}) = s := by
    intro s hs
    rw [Multiset.map_map]
    conv_rhs => rw [← Multiset.map_id s]
    exact Multiset.map_congr rfl fun κ hκ => hf.leftInvOn_invFunOn (hs κ hκ)
  rw [← key w fun κ hκ => Multiset.mem_add.2 (Or.inl hκ), h, key w' fun κ hκ => Multiset.mem_add.2 (Or.inr hκ)]

theorem sep_atTop {n : ℕ} {α : ℕ → Fin n → ℂ} (hα : ∀ i l, ‖α i l‖ = 1) (hg : ∀ i, Gen i (Finset.univ.val.map (α i)))
    (κ κ' : Fin n → ℤ) (hd : ∑ l, κ l = ∑ l, κ' l) : ∀ᶠ i in atTop, mon (α i) κ = mon (α i) κ' → κ = κ' := by
  have hb : ∀ᶠ i : ℕ in atTop, ∀ l, |(κ - κ') l| ≤ i := by
    rw [eventually_all]
    intro l
    filter_upwards [eventually_ge_atTop ((κ - κ') l).natAbs] with i hi
    rw [← Int.natCast_natAbs]
    exact_mod_cast hi
  filter_upwards [hb] with i hi he
  by_contra hne
  refine hg i n (α i) rfl (κ - κ') (sub_ne_zero.2 hne) ?_ hi ?_
  · simp [Finset.sum_sub_distrib, hd]
  · change mon (α i) (κ - κ') = 1
    rw [sub_eq_add_neg, mon_add' (hα i), he, ← mon_add' (hα i), add_neg_cancel, mon_zero']

theorem wt_unique {n : ℕ} {α : ℕ → Fin n → ℂ} (hα : ∀ i l, ‖α i l‖ = 1) (hg : ∀ i, Gen i (Finset.univ.val.map (α i)))
    {𝒰 : Ultrafilter ℕ} (hU : (𝒰 : Filter ℕ) ≤ atTop) {d : ℤ} {w w' : Multiset (Fin n → ℤ)} (hw : ∀ κ ∈ w, ∑ l, κ l = d)
    (hw' : ∀ κ ∈ w', ∑ l, κ l = d) (h : ∀ᶠ i in (𝒰 : Filter ℕ), w.map (mon (α i)) = w'.map (mon (α i))) : w = w' := by
  have hd : ∀ κ ∈ (w + w').toFinset, ∑ l, κ l = d := fun κ hκ =>
    (Multiset.mem_add.1 (Multiset.mem_toFinset.1 hκ)).elim (hw κ) (hw' κ)
  have hs : ∀ᶠ i in atTop, ∀ κ ∈ (w + w').toFinset, ∀ κ' ∈ (w + w').toFinset, mon (α i) κ = mon (α i) κ' → κ = κ' := by
    rw [eventually_all_finset]
    intro κ hκ
    rw [eventually_all_finset]
    intro κ' hκ'
    exact sep_atTop hα hg κ κ' ((hd κ hκ).trans (hd κ' hκ').symm)
  obtain ⟨i, h1, h2⟩ := (h.and (hs.filter_mono hU)).exists
  exact eq_of_map_injOn _ w w' (fun κ hκ κ' hκ' e => h2 κ (Multiset.mem_toFinset.2 hκ) κ' (Multiset.mem_toFinset.2 hκ') e) h1

theorem sum_eq_add_of_mem_tadd {n : ℕ} {d d' : ℤ} {w w' : Multiset (Fin n → ℤ)} (hw : ∀ κ ∈ w, ∑ l, κ l = d) (hw' : ∀ κ ∈ w', ∑ l, κ l = d') :
    ∀ κ ∈ pairwiseSums₂ w w', ∑ l, κ l = d + d' := by
  intro κ hκ
  obtain ⟨κ₁, h1, h2⟩ := Multiset.mem_bind.1 hκ
  obtain ⟨κ₂, h3, rfl⟩ := Multiset.mem_map.1 h2
  rw [← hw κ₁ h1, ← hw' κ₂ h3, ← Finset.sum_add_distrib]
  rfl

def grp {T : Type} [AddCommGroup T] : Multiset T →+ AddMonoidAlgebra ℂ T :=
  Multiset.sumAddMonoidHom.comp (Multiset.mapAddMonoidHom fun t => AddMonoidAlgebra.single t (1 : ℂ))

theorem grp_apply {T : Type} [AddCommGroup T] (w : Multiset T) : grp w = (w.map fun t => AddMonoidAlgebra.single t (1 : ℂ)).sum := rfl

theorem grp_tadd_eq_mul {T : Type} [AddCommGroup T] (w w' : Multiset T) : grp (pairwiseSums₂ w w') = grp w * grp w' := by
  rw [grp_apply, grp_apply, grp_apply, pairwiseSums₂, Multiset.map_bind, Multiset.sum_bind, ← Multiset.sum_map_mul_right]
  congr 1
  refine Multiset.map_congr rfl fun κ _ => ?_
  rw [← Multiset.sum_map_mul_left, Multiset.map_map]
  congr 1
  refine Multiset.map_congr rfl fun κ' _ => ?_
  simp [AddMonoidAlgebra.single_mul_single]

theorem exists_map {n : ℕ} (D : Based n) {T : Type} [AddCommGroup T] (wt : D.O → Multiset T) (h1 : wt D.one = {0})
    (hm : ∀ o o', pairwiseSums₂ (wt o) (wt o') = (D.b.repr (D.b o * D.b o')).sum fun y k => k.toNat • wt y)
    (hc : ∀ o, ((wt o).card : ℤ) = D.rk (D.b o)) (hd : ∀ o, wt (D.du o) = (wt o).map (-·)) : ∃ Ψ : D.Map T, Ψ.wt = wt := by
  obtain ⟨f, hf⟩ : ∃ f : D.A →ₗ[ℤ] AddMonoidAlgebra ℂ T, f = D.b.constr ℤ fun o => grp (wt o) := ⟨_, rfl⟩
  have fb : ∀ o, f (D.b o) = grp (wt o) := fun o => by rw [hf, Module.Basis.constr_basis]
  have fbb : ∀ o o', f (D.b o * D.b o') = f (D.b o) * f (D.b o') := by
    intro o o'
    rw [fb, fb, ← grp_tadd_eq_mul, hm, hf, Module.Basis.constr_apply, map_finsuppSum]
    refine Finsupp.sum_congr fun y _ => ?_
    rw [map_nsmul, ← natCast_zsmul, Int.toNat_of_nonneg (D.nonneg o o' y)]
  have fm : ∀ r r', f (r * r') = f r * f r' := by
    rw [LinearMap.map_mul_iff]
    refine D.b.ext fun o => D.b.ext fun o' => ?_
    simpa using fbb o o'
  have f1 : f 1 = 1 := by
    rw [← D.b_one, fb, h1, grp_apply, Multiset.map_singleton, Multiset.sum_singleton, AddMonoidAlgebra.one_def]
  exact ⟨⟨⟨⟨⟨f, f1⟩, fm⟩, f.map_zero, f.map_add⟩, wt, fb, hc, hd⟩, rfl⟩

theorem exists_repr_ne_zero_of_repr_mul_ne_zero {n : ℕ} (D : Based n) (r : D.A) (o' y : D.O) (h : D.b.repr (r * D.b o') y ≠ 0) :
    ∃ o, D.b.repr r o ≠ 0 ∧ D.b.repr (D.b o * D.b o') y ≠ 0 := by
  have e : r = ∑ o ∈ (D.b.repr r).support, D.b.repr r o • D.b o := by
    conv_lhs => rw [← D.b.linearCombination_repr r, Finsupp.linearCombination_apply, Finsupp.sum]
  rw [e, Finset.sum_mul, map_sum, Finsupp.finset_sum_apply] at h
  obtain ⟨o, h1, h2⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  refine ⟨o, Finsupp.mem_support_iff.1 h1, fun h3 => h2 ?_⟩
  rw [smul_mul_assoc, map_smul, Finsupp.smul_apply, h3, smul_zero]

theorem ind {n : ℕ} (D : Based n) (p : D.O → Prop) (h1 : p D.one) (hx : p D.x) (hd : p (D.du D.x))
    (hm : ∀ o o' y, p o → p o' → D.b.repr (D.b o * D.b o') y ≠ 0 → p y) (o : D.O) : p o := by
  have pw : ∀ (r : D.A) (u : D.O), p u → (∀ y, D.b.repr r y ≠ 0 → p y) → ∀ (a : ℕ) y, D.b.repr (r * D.b u ^ a) y ≠ 0 → p y := by
    intro r u hu hr a
    induction a with
    | zero => simpa using hr
    | succ a ih =>
      intro y hy
      rw [pow_succ, ← mul_assoc] at hy
      obtain ⟨o, e1, e2⟩ := exists_repr_ne_zero_of_repr_mul_ne_zero D _ _ _ hy
      exact hm o u y (ih o e1) hu e2
  have p1 : ∀ y, D.b.repr 1 y ≠ 0 → p y := by
    intro y hy
    rw [← D.b_one, D.b.repr_self] at hy
    have : y = D.one := by
      by_contra c
      exact hy (Finsupp.single_eq_of_ne c)
    rwa [this]
  obtain ⟨a, c, h⟩ := D.gen o
  refine pw _ _ hd (fun y hy => pw 1 _ hx p1 a y ?_) c o h
  rwa [one_mul]

section
variable {n : ℕ} {F : ℕ → Fam n} {𝒰 : Ultrafilter ℕ} {D : Based n} {𝒬 : Set D.Point} (L : Limit F 𝒰 D 𝒬)
  (v : ∀ i, (F i).P) (α : ℕ → Fin n → ℂ)

def IsWt (o : D.O) (w : Multiset (Fin n → ℤ)) : Prop :=
  (∀ κ ∈ w, ∑ l, κ l = L.deg o) ∧ ∀ᶠ i in (𝒰 : Filter ℕ), w.map (mon (α i)) = L.z o i (v i)

theorem isWt_one : IsWt L v α D.one {0} := by
  have hd : L.deg D.one = 0 := by
    have := L.occ D.one 0 0 (by rw [pow_zero, pow_zero, mul_one, ← D.b_one, D.b.repr_self]; simp)
    simpa using this
  refine ⟨fun κ hκ => ?_, ?_⟩
  · rw [Multiset.mem_singleton.1 hκ, hd]; simp
  · filter_upwards [L.one] with i hi
    rw [hi, Multiset.map_singleton, mon_zero']

variable {v α}

theorem isWt_x (h : ∀ i, Finset.univ.val.map (α i) = (F i).c (v i)) :
    IsWt L v α D.x (Finset.univ.val.map fun l => Pi.single l 1) := by
  have hd : L.deg D.x = 1 := by
    have := L.occ D.x 1 0 (by rw [pow_zero, pow_one, mul_one, D.b.repr_self]; simp)
    simpa using this
  refine ⟨fun κ hκ => ?_, ?_⟩
  · obtain ⟨l, -, rfl⟩ := Multiset.mem_map.1 hκ
    rw [hd]; simp
  · filter_upwards [L.x] with i hi
    rw [hi, ← h, Multiset.map_map]
    exact Multiset.map_congr rfl fun l _ => mon_single' _ l

theorem isWt_dual (hα : ∀ i l, ‖α i l‖ = 1) {o : D.O} {w : Multiset (Fin n → ℤ)} (h : IsWt L v α o w) :
    IsWt L v α (D.du o) (w.map (-·)) := by
  refine ⟨fun κ hκ => ?_, ?_⟩
  · obtain ⟨κ', h1, rfl⟩ := Multiset.mem_map.1 hκ
    rw [L.deg_dual, ← h.1 κ' h1]; simp
  · filter_upwards [L.dual o, h.2] with i hi h2
    rw [hi]
    change _ = Multiset.map conj (L.z o i (v i))
    rw [← h2, Multiset.map_map, Multiset.map_map]
    exact Multiset.map_congr rfl fun κ _ => mon_neg' (hα i) κ

theorem eventually_map_mon_tadd_eq_sum (hα : ∀ i l, ‖α i l‖ = 1) {o o' : D.O} {w w' : Multiset (Fin n → ℤ)} (h : IsWt L v α o w) (h' : IsWt L v α o' w') :
    ∀ᶠ i in (𝒰 : Filter ℕ), (pairwiseSums₂ w w').map (mon (α i)) = (D.b.repr (D.b o * D.b o')).sum fun y k => k.toNat • L.z y i (v i) := by
  filter_upwards [L.mul o o', h.2, h'.2] with i hi h1 h2
  rw [map_mon_pairwiseSums (hα i), h1, h2, hi]

theorem isWt_mul (hα : ∀ i l, ‖α i l‖ = 1) {o o' y : D.O} {w w' : Multiset (Fin n → ℤ)} (h : IsWt L v α o w)
    (h' : IsWt L v α o' w') (hy : D.b.repr (D.b o * D.b o') y ≠ 0) : ∃ u, IsWt L v α y u := by
  have hk : (D.b.repr (D.b o * D.b o') y).toNat ≠ 0 := by
    have := D.nonneg o o' y
    omega
  have e : ∀ᶠ i in (𝒰 : Filter ℕ), ∃ u ∈ ((pairwiseSums₂ w w').powerset.toFinset : Set (Multiset (Fin n → ℤ))), u.map (mon (α i)) = L.z y i (v i) := by
    filter_upwards [eventually_map_mon_tadd_eq_sum L hα h h'] with i hi
    have hle : L.z y i (v i) ≤ (pairwiseSums₂ w w').map (mon (α i)) := by
      rw [hi, Finsupp.sum]
      refine le_trans ?_ (Finset.single_le_sum (f := fun y => (D.b.repr (D.b o * D.b o') y).toNat • L.z y i (v i))
        (fun _ _ => Multiset.zero_le _) (Finsupp.mem_support_iff.2 hy))
      obtain ⟨k, hk'⟩ := Nat.exists_eq_succ_of_ne_zero hk
      simp only [hk', Nat.succ_eq_add_one, succ_nsmul]
      exact Multiset.le_add_left _ _
    obtain ⟨u, h1, h2⟩ := exists_le_map _ _ _ hle
    exact ⟨u, by simpa using h1, h2⟩
  obtain ⟨u, h1, h2⟩ := (Ultrafilter.eventually_exists_mem_iff (Finset.finite_toSet _)).1 e
  have h3 : u ≤ pairwiseSums₂ w w' := by simpa using h1
  refine ⟨u, fun κ hκ => ?_, h2⟩
  rw [L.deg_mul o o' y hy]
  exact sum_eq_add_of_mem_tadd h.1 h'.1 κ (Multiset.mem_of_le h3 hκ)
end
end GenericMap

open GenericMap in
theorem s_generic : St_generic := by
  intro n F 𝒰 D 𝒬 L hU hG
  choose v hv using hG
  choose α hα using fun i => exists_enum ((F i).c (v i)) ((F i).card (v i))
  have h1 : ∀ i l, ‖α i l‖ = 1 := fun i l =>
    ((F i).unit _ (F i).mem).2 (v i) _ (hα i ▸ Multiset.mem_map_of_mem _ (Finset.mem_univ_val l))
  have hg : ∀ i, Gen i (Finset.univ.val.map (α i)) := fun i => hα i ▸ hv i
  have ex : ∀ o, ∃ w, IsWt L v α o w := by
    refine ind D _ ⟨_, isWt_one L v α⟩ ⟨_, isWt_x L hα⟩ ⟨_, isWt_dual L h1 (isWt_x L hα)⟩ ?_
    rintro o o' y ⟨w, h⟩ ⟨w', h'⟩ hy
    exact isWt_mul L h1 h h' hy
  choose wt hwt using ex
  have un : ∀ o w, IsWt L v α o w → wt o = w := fun o w h =>
    wt_unique h1 hg hU (hwt o).1 h.1 (by
      filter_upwards [(hwt o).2, h.2] with i e1 e2
      rw [e1, e2])
  have hm : ∀ o o', pairwiseSums₂ (wt o) (wt o') = (D.b.repr (D.b o * D.b o')).sum fun y k => k.toNat • wt y := by
    intro o o'
    refine wt_unique h1 hg hU (sum_eq_add_of_mem_tadd (hwt o).1 (hwt o').1) ?_ ?_
    · intro κ hκ
      rw [Finsupp.sum, Multiset.mem_sum] at hκ
      obtain ⟨y, hy, hk⟩ := hκ
      rw [← L.deg_mul o o' y (Finsupp.mem_support_iff.1 hy)]
      exact (hwt y).1 κ (Multiset.mem_of_mem_nsmul hk)
    · have e : ∀ᶠ i in (𝒰 : Filter ℕ), ∀ y ∈ (D.b.repr (D.b o * D.b o')).support, (wt y).map (mon (α i)) = L.z y i (v i) :=
        (eventually_all_finset _).2 fun y _ => (hwt y).2
      filter_upwards [e, eventually_map_mon_tadd_eq_sum L h1 (hwt o) (hwt o')] with i e1 e2
      rw [e2, Finsupp.sum, Finsupp.sum]
      refine Eq.trans ?_ (map_sum (Multiset.mapAddMonoidHom (mon (α i))) _ _).symm
      refine Finset.sum_congr rfl fun y hy => ?_
      rw [map_nsmul, ← e1 y hy]
      rfl
  have hc : ∀ o, ((wt o).card : ℤ) = D.rk (D.b o) := by
    intro o
    obtain ⟨i, e1, e2⟩ := ((hwt o).2.and (L.mem o)).exists
    rw [← e2.2 (v i), ← e1, Multiset.card_map]
  obtain ⟨Ψ, hΨ⟩ := exists_map D wt (un _ _ (isWt_one L v α)) hm hc fun o => un _ _ (isWt_dual L h1 (hwt o))
  refine ⟨Ψ, ?_⟩
  unfold Based.Map.Generic
  rw [hΨ]
  exact un _ _ (isWt_x L hα)

end UnramifiedPlaces.PotentialAutomorphy
