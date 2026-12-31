import Gln.ArtinConjecture.SolubleLayers.ZetaCocycles.KroneckerCocycle.Coboundary
noncomputable section
namespace ArtinSoluble.X.Z4.Tits
open ArtinSoluble.Z.K Module
variable {T M : Type} [CommRing T] [AddCommGroup M] [Module T M]

section
variable {G : Type} [Group G] (ρ : Representation T G M) (S : Submonoid T) (P : Subgroup G)

def eqv : Submodule T (List G → M) where
  carrier := {η | η [] = 0 ∧ ∀ g ∈ P, ∀ s, η (s.map (g * ·)) = ρ g (η s)}
  zero_mem' := by simp
  add_mem' a b := ⟨by simp [a.1, b.1], fun g m => by simp [a.2 g m, b.2 g m]⟩
  smul_mem' _ _ a := ⟨by simp [a.1], fun g m => by simp [a.2 g m]⟩

def KillsEquivariantCohomology (D : List G → Prop) : Prop := ∀ n, ∀ η ∈ eqv ρ P, (∀ s, D s → s.length = n + 1 → cob η s = 0) →
  ∃ t ∈ S, ∃ β ∈ eqv ρ P, ∀ s, D s → s.length = n → cob β s = t • η s

variable {ρ S P} {η : List G → M} {D D' Low : List G → Prop} {P' : Subgroup G}

theorem eqv_cob (h : η ∈ eqv ρ P) : cob η ∈ eqv ρ P := ⟨rfl, fun g m s => by simp only [cob_map, map_cob, h.2 g m]⟩

theorem cob_fix (t : T) (η β : List G → M) (s) : cob (t • η - cob β) s = t • cob η s :=
  (cob_sub (c := fun s => t • η s)).trans (by rw [cob_smul, cob_cob, sub_zero])

theorem prism_map {f g e : G → G} (a : ∀ x, f (e x) = e (f x)) (b : ∀ x, g (e x) = e (g x)) (η : List G → M) (s : List G) :
    prism f g η (s.map e) = prism f g (fun t => η (t.map e)) s := by
  induction s generalizing η <;> simp [prism, Function.comp_def, *]

theorem KillsEquivariantCohomology.base (h : KillsEquivariantCohomology (ρ.comp P.subtype) S ⊤ ⊤) {Y : G → Prop} (le : ∀ g ∈ P, Y g) : KillsEquivariantCohomology ρ S P (∀ g ∈ ·, Y g) := by
  intro n η e cl
  obtain ⟨r, hr⟩ : ∃ r : G → P, ∀ (γ : P) g, r (γ * g) = γ * r g := by
    obtain ⟨_, h, -⟩ := P.exists_isComplement_right 1
    exact ⟨fun g => (h.equiv g).1, fun γ g => congrArg Prod.fst (h.equiv_mul_left γ g)⟩
  obtain ⟨t, m, β, b, k⟩ := h n (fun s => η (s.map Subtype.val)) ⟨e.1, fun g _ s => .trans (by simp only [List.map_map]; rfl) (e.2 g g.2 _)⟩
    fun s _ l => (cob_map ..).symm.trans (cl _ (List.forall_mem_map.2 fun g _ => le _ g.2) ((List.length_map _).trans l))
  refine ⟨t, m, fun s => β (s.map r) + t • prism (fun g => (r g).1) id η s, ⟨by simp [b.1, prism], fun g m s => ?_⟩, fun s d l => ?_⟩
  · have := b.2 ⟨g, m⟩ trivial (s.map r)
    simp only [map_add, map_smul, map_prism, prism_map (f := fun g => (r g).1) (g := id) (e := (g * ·))
      (fun x => congrArg Subtype.val (hr ⟨g, m⟩ x)) fun _ => rfl, e.2 g m, List.map_map, Function.comp_def, hr ⟨g, m⟩] at this ⊢
    rw [this]; rfl
  have z : prism (fun g => (r g).1) id (cob η) s = 0 := prism_mem (S := (⊥ : AddSubgroup M)) fun u a b => cl u (fun g m => by
    obtain ⟨x, m, rfl | rfl⟩ := a g m
    exacts [le _ (r x).2, d _ m]) (l ▸ b)
  rw [cob_add, cob_smul, cob_prism, z, ← cob_map, k _ trivial (by simpa using l), List.map_map]
  simp [smul_sub, Function.comp_def]

theorem KillsEquivariantCohomology.step (a : KillsEquivariantCohomology ρ S P fun s => D s ∧ Low s) (b : KillsEquivariantCohomology ρ S P' D') (c : KillsEquivariantCohomology ρ S P' fun s => D' s ∧ Low s) (le : P' ≤ P) (sub : D' ≤ D)
    (face : ∀ {t s}, t ⊆ s → (Low s → Low t) ∧ (D' s → D' t)) (nil : Low []) (inv : ∀ g s, Low (s.map (g * ·)) ↔ Low s)
    (tr : ∀ s, D s → ¬ Low s → ∃ g ∈ P, D' (s.map (g * ·))) (st : ∀ s, ¬ Low s → D' s → ∀ g ∈ P, D' (s.map (g * ·)) → g ∈ P') : KillsEquivariantCohomology ρ S P D := by
  rintro (_ | n) η e cl
  · exact ⟨1, S.one_mem, 0, zero_mem _, fun s _ l => by rw [List.length_eq_zero_iff.1 l, e.1, smul_zero]; rfl⟩
  obtain ⟨t, ht, β, eβ, a⟩ := a _ η e fun s h => cl s h.1
  obtain ⟨θ, eq, eθ⟩ : ∃ θ, θ = t • η - cob β ∧ θ ∈ eqv ρ P := ⟨_, rfl, sub_mem (Submodule.smul_mem _ t e) (eqv_cob eβ)⟩
  have z (s d k l) : θ s = 0 := eq ▸ sub_eq_zero.2 (a s ⟨d, k⟩ l).symm
  obtain ⟨u, hu, γ, eγ, γ0, hγ⟩ : ∃ u ∈ S, ∃ γ ∈ eqv ρ P', (∀ s, D' s ∧ Low s → s.length = n → γ s = 0) ∧
      ∀ s, D' s → s.length = n + 1 → cob γ s = u • θ s := by
    obtain ⟨u, hu, γ, eγ, b⟩ := b (n + 1) θ ⟨eθ.1, fun g m => eθ.2 g (le m)⟩ fun s d l => by rw [eq, cob_fix, cl s (sub s d) l, smul_zero]
    obtain ⟨v, hv, δ, eδ, c⟩ := c n γ eγ fun s d l => by rw [b s d.1 l, z s (sub s d.1) d.2 l, smul_zero]
    exact ⟨_, mul_mem hv hu, _, sub_mem (Submodule.smul_mem _ v eγ) (eqv_cob eδ), fun s d l => sub_eq_zero.2 (c s d l).symm,
      fun s d l => by rw [cob_fix, b s d l, mul_smul]⟩
  let R (s : List G) (g) := ¬ Low s ∧ g ∈ P ∧ D' (s.map (g * ·))
  have mm (g h) (s : List G) : (s.map (h * ·)).map (g * ·) = s.map (g * h * ·) := by simp [mul_assoc]
  have ex (s) : ∃ x, (∀ g, R s g → ρ g x = γ (s.map (g * ·))) ∧ ((∀ g, ¬ R s g) → x = 0) := by
    obtain ⟨g, k⟩ | no := em (∃ g, R s g)
    · refine ⟨ρ g⁻¹ (γ (s.map (g * ·))), fun h r => ?_, fun n => (n g k).elim⟩
      have e := mm (h * g⁻¹) g s
      rw [inv_mul_cancel_right] at e
      rw [← e, eγ.2 (h * g⁻¹) (st _ (mt (inv ..).1 k.1) k.2.2 _ (mul_mem r.2.1 (inv_mem k.2.1)) (e ▸ r.2.2)), map_mul]; rfl
    · exact ⟨0, fun g r => (no ⟨g, r⟩).elim, fun _ => rfl⟩
  choose B hB B0 using ex
  have low {s} (h : Low s) := B0 s fun _ r => r.1 h
  have eB : B ∈ eqv ρ P := ⟨low nil, fun g m s => by
    have k (h) : R (s.map (g * ·)) h ↔ R s (h * g) := by simp only [R, inv, mm, P.mul_mem_cancel_right m]
    obtain ⟨h, r⟩ | no := em (∃ h, R s (h * g))
    · apply (ρ.apply_bijective h).1
      rw [hB _ _ ((k h).2 r), mm, ← hB _ _ r, map_mul]; rfl
    · rw [B0 _ fun h r => no ⟨h, (k h).1 r⟩, B0 s fun h r => no ⟨h * g⁻¹, by rwa [inv_mul_cancel_right]⟩, map_zero]⟩
  suffices ∀ s, D s → s.length = n + 1 → cob B s = u • θ s from ⟨_, mul_mem hu ht, fun s => B s + u • β s, add_mem eB (Submodule.smul_mem _ u eβ),
    fun s d l => by rw [cob_add, cob_smul, this s d l, eq]; simp [smul_sub, mul_smul]⟩
  intro s d l
  by_cases k : Low s
  · rw [z s d k l, smul_zero, cob_congr fun t h _ => low ((face h).1 k), cob_zero]
  obtain ⟨g, m, d⟩ := tr s d k
  apply (ρ.apply_bijective g).1
  rw [map_smul, ← eθ.2 g m, ← (eqv_cob eB).2 g m, ← hγ _ d (by simpa using l)]
  refine cob_congr fun t h e => ?_
  by_cases k : Low t
  · rw [low k, γ0 t ⟨(face h).2 d, k⟩ (by simpa [l] using e)]
  · simpa using hB t 1 ⟨k, P.one_mem, by simpa using (face h).2 d⟩
end

variable {K : Type} [Field K] {N : ℕ}
open Matrix

theorem exists_move {V : Type} [AddCommGroup V] [Module K V] [FiniteDimensional K V] {A B C : Submodule K V} (a : A ≤ C) (b : B ≤ C)
    (d : finrank K A = finrank K B) : ∃ g : V ≃ₗ[K] V, (∀ v ∈ A, g v ∈ B) ∧ ∀ v, g v - v ∈ C := by
  have f := (Submodule.comapSubtypeEquivOfLe a).trans ((LinearEquiv.ofFinrankEq _ _ d).trans (Submodule.comapSubtypeEquivOfLe b).symm)
  obtain ⟨g, h⟩ := Submodule.exists_linearEquiv_restrict_eq f
  obtain ⟨D, c⟩ := C.exists_isCompl
  obtain ⟨e, he⟩ : ∃ e : (C × D) ≃ₗ[K] V, ∀ x, e x = x.1 + x.2 := ⟨C.prodEquivOfIsCompl D c, fun _ => rfl⟩
  refine ⟨e.symm.trans ((g.prodCongr (.refl K D)).trans e), fun v m => ?_, e.surjective.forall.2 fun x => ?_⟩
  · have := (f ⟨⟨v, a m⟩, m⟩).2
    rw [h] at this
    simpa [he, show e.symm v = (⟨v, a m⟩, 0) by simp [e.symm_apply_eq, he]] using this
  · rw [LinearEquiv.trans_apply, e.symm_apply_apply]; simpa [he] using sub_mem (g x.1).2 x.1.2

variable (K N) in
def flag (m : ℕ) : Submodule K (Fin N → K) := .pi {i | m ≤ i.1} ⊥

theorem flag_mono : Monotone (flag K N) := fun _ _ l _ h i k => h i (l.trans k)

theorem rank_flag {m} (l : m ≤ N) : finrank K (flag K N m) = m := by
  refine (LinearEquiv.ofBijective ((LinearMap.funLeft K K (Fin.castLE l)).domRestrict (flag K N m)) ⟨fun x y e => ?_, fun x =>
    ⟨⟨fun i => if h : i.1 < m then x ⟨i, h⟩ else 0, fun i h => dif_neg (not_lt.2 h)⟩, funext fun i => dif_pos i.2⟩⟩).finrank_eq.trans (finrank_fin_fun K)
  ext i
  exact (lt_or_ge i.1 m).elim (fun h => congrFun e ⟨i, h⟩) fun h => Eq.trans (x.2 i h) (Eq.symm (y.2 i h))

def Keeps (j : ℕ) (g : GL (Fin N) K) : Prop := ∀ v ∈ flag K N j, g.1 *ᵥ v ∈ flag K N j

theorem single_mem {j} {c : Fin N} (h : c.1 < j) : Pi.single c 1 ∈ flag K N j := fun _ k => Pi.single_eq_of_ne (Fin.ne_of_gt (h.trans_le k)) _

theorem keeps_iff {j} {g : GL (Fin N) K} : Keeps j g ↔ ∀ r c : Fin N, j ≤ r.1 → c.1 < j → g.1 r c = 0 :=
  ⟨fun h r c a b => by simpa using h _ (single_mem b) r a, fun h v m r a => show ∑ c, g.1 r c * v c = 0 from Finset.sum_eq_zero fun c _ => mul_eq_zero.2 ((lt_or_ge c.1 j).imp (h r c a) (m c))⟩

variable [NeZero N]

def sp (s : List (GL (Fin N) K)) : Submodule K (Fin N → K) := ⨆ g ∈ s, K ∙ (g.1 *ᵥ Pi.single 0 1)

theorem listSpan_le_iff {s} {W : Submodule K (Fin N → K)} : sp s ≤ W ↔ ∀ g ∈ s, g.1 *ᵥ Pi.single 0 1 ∈ W := by
  simp only [sp, iSup_le_iff, Submodule.span_singleton_le_iff_mem]

theorem span_map_mul_le_iff {s : List (GL (Fin N) K)} {g W} : sp (s.map (g * ·)) ≤ W ↔ sp s ≤ Submodule.comap g.1.mulVecLin W := by
  simp only [listSpan_le_iff, List.forall_mem_map, Submodule.mem_comap, mulVecLin_apply, mulVec_mulVec, Units.val_mul]

theorem acy {ρ : Representation T (GL (Fin N) K) M} {S} {P : Finset ℕ → Subgroup (GL (Fin N) K)} (mem : ∀ {σ g}, g ∈ P σ ↔ ∀ j ∈ σ, Keeps j g)
    (h : ∀ σ, (∃ j ∈ σ, 0 < j ∧ j < N) → KillsEquivariantCohomology (ρ.comp (P σ).subtype) S ⊤ ⊤) (r) (lt : r < N) (σ m) (le : r ≤ m) (ge : ∀ j ∈ σ, m ≤ j) :
    KillsEquivariantCohomology ρ S (P σ) fun s => sp s ≤ flag K N m ∧ finrank K (sp s) ≤ r := by
  induction r generalizing σ m with
  | zero =>
    refine fun n η e _ => ⟨1, S.one_mem, 0, zero_mem _, ?_⟩
    rintro (_ | ⟨g, s⟩) ⟨-, d⟩ -
    · rw [e.1, smul_zero]; rfl
    simpa using eq_zero_of_mulVec_eq_zero g.det.ne_zero (listSpan_le_iff.1 (Submodule.finrank_eq_zero.1 (Nat.le_zero.1 d)).le g List.mem_cons_self)
  | succ r ih =>
  have rk := rank_flag (K := K) lt.le
  have mi {g} : g ∈ P (insert (r + 1) σ) ↔ Keeps (r + 1) g ∧ g ∈ P σ := by simp only [mem, Finset.forall_mem_insert]
  refine .step (Low := fun s => finrank K (sp s) ≤ r) (D' := (sp · ≤ flag K N (r + 1))) ?_ ?_
    (ih (by omega) (insert (r + 1) σ) (r + 1) r.le_succ (by simpa using fun j m => le.trans (ge j m))) (fun _ m => (mi.1 m).2)
    (fun s h => ⟨LE.le.trans h (flag_mono le), (Submodule.finrank_mono h).trans rk.le⟩) (fun {t s} h => ?_) ?_ (fun g s => ?_) (fun s d k => ?_) fun s k d g m e => ?_
  · simpa only [and_assoc, show ∀ x, x ≤ r + 1 ∧ x ≤ r ↔ x ≤ r by omega] using ih (by omega) σ m (by omega) ge
  · simp only [listSpan_le_iff]
    exact (h _ ⟨_, Finset.mem_insert_self .., r.succ_pos, lt⟩).base fun g m => (mi.1 m).1 _ (single_mem r.succ_pos)
  · have l : sp t ≤ sp s := listSpan_le_iff.2 fun g m => listSpan_le_iff.1 le_rfl g (h m)
    exact ⟨(Submodule.finrank_mono l).trans, l.trans⟩
  · exact (Submodule.finrank_eq_zero.2 (by simp [sp])).trans_le r.zero_le
  · rw [show sp (s.map (g * ·)) = (sp s).map (g.toLin.toLinearEquiv : _ →ₗ[K] _) from
      eq_of_forall_ge_iff fun W => span_map_mul_le_iff.trans Submodule.map_le_iff_le_comap.symm, LinearEquiv.finrank_map_eq]
  · obtain ⟨f, a, b⟩ := exists_move d.1 (flag_mono le) (by omega)
    obtain ⟨g, rfl⟩ := (GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv K (Fin N → K))).surjective f
    exact ⟨g, mem.2 fun j m v h => (Submodule.sub_mem_iff_left _ h).1 (flag_mono (ge j m) (b v)), span_map_mul_le_iff.2 a⟩
  · exact mi.2 ⟨(Submodule.eq_of_le_of_finrank_le d (by omega)).ge.trans (span_map_mul_le_iff.1 e), m⟩

end ArtinSoluble.X.Z4.Tits
