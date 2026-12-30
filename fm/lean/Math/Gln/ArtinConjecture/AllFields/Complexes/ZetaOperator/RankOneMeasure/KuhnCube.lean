import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.TopClass
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.KuhnCube
import Gln.ArtinConjecture.AllFields.Chains.Shuffle
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.RankOneMeasure
open Ch
open Kron (kuhn map_kuhn)
variable {Γ I 𝒜 Y Y' M : Type} [Group Γ] [AddCommGroup M] {𝔉 : Fib Γ I} {n : ℕ} {α : Γ →* Equiv.Perm 𝒜} {good : Set 𝒜} {f : List 𝒜 → List I → ℤ}
  {mv : Γ →* Equiv.Perm Y} {ℓ : Y → 𝒜}

def vol : List (I → ℤ) → List I → ℤ
  | [], s => Shuffle.e1 s
  | x :: xs, a :: b :: s => (x b - x a) * vol xs (b :: s)
  | _ :: _, _ => 0

theorem vol_closed (xs : List (I → ℤ)) (s) : cob (fun t => vol xs t) s = 0 := by
  induction xs generalizing s with
  | nil => simpa [vol] using Shuffle.cob_e1 (s := s) (1 : ℤ)
  | cons x xs ih =>
    obtain _ | ⟨a, _ | ⟨b, _ | ⟨c, s⟩⟩⟩ := s
    iterate 3 simp [ArtinSoluble.Z.K.cob_cons, vol]
    have := ih (b :: c :: s)
    simp only [ArtinSoluble.Z.K.cob_cons, vol, ArtinSoluble.Z.K.cob_mul] at this ⊢
    linear_combination (x a - x b) * this

theorem vol_map {xs : List (I → ℤ)} (g : I → I) (h : ∀ x ∈ xs, ∃ c, ∀ a, x (g a) = c + x a) (s : List I) : vol xs (s.map g) = vol xs s := by
  induction xs generalizing s with
  | nil => simp [vol]
  | cons x xs ih =>
    obtain ⟨⟨c, e⟩, h⟩ := List.forall_mem_cons.1 h
    obtain _ | ⟨a, _ | ⟨b, s⟩⟩ := s
    iterate 2 simp [vol]
    simp [vol, e, ← ih h (b :: s)]

theorem vol_const {xs : List (I → ℤ)} {x} (m : x ∈ xs) {s : List I} (c : ℤ) (h : ∀ a ∈ s, x a = c) : vol xs s = 0 := by
  induction xs generalizing s with
  | nil => simp at m
  | cons y xs ih =>
    obtain _ | ⟨a, _ | ⟨b, s⟩⟩ := s
    iterate 2 simp [vol]
    obtain rfl | m := List.mem_cons.1 m
    · simp [vol, h]
    · rw [vol, ih m (List.forall_mem_cons.1 h).2, mul_zero]

theorem vol_ofFn (x : Fin n → I → ℤ) (v : Fin (n + 1) → I) : vol (.ofFn x) (.ofFn v) = ∏ i, (x i (v i.succ) - x i (v i.castSucc)) := by
  induction n with
  | zero => simp [vol]
  | succ n ih =>
    have := ih (fun i => x i.succ) fun i => v i.succ
    simp only [List.ofFn_succ, vol] at this ⊢
    rw [this, Fin.prod_univ_succ]; rfl

theorem kuhn_vol (x : Fin n → I → ℤ) (v : Finset (Fin n) → I) (h : ∀ i, ∃ c, ∀ T, x i (v T) = (if i ∈ T then 1 else 0) + c) :
    kuhn (vol (.ofFn x)) v = 1 := by
  choose c h using h
  have (π : Equiv.Perm (Fin n)) : vol (.ofFn x) (.ofFn fun i : Fin (n + 1) => v {j | (π j).1 < i.1}) = if π = 1 then 1 else 0 := by
    rw [vol_ofFn, Finset.prod_congr rfl (g := fun i => if π i = i then 1 else 0) fun i _ => ?_, Fintype.prod_boole]
    · simp [Equiv.ext_iff]
    · simp only [h, Finset.mem_filter_univ, Fin.val_succ, Fin.val_castSucc]; split_ifs <;> omega
  simp only [Kron.kuhn_eq, this]; simp

theorem top_kuhn (hf : 𝔉.IsFund n α good f) (ok : ∀ s, 𝔉.ok s) (h : IsCocompactLabelling α good mv ℓ) (o : Y) (tr : ∀ y, ∃ γ, mv γ y = o) (v : Finset (Fin n) → I)
    (cyc : ∀ (M : Type) [AddCommGroup M] (b : List I → M), (∀ s, 𝔉.bd s → b s = 0) → (∀ γ, mv γ o = o → ∀ s, b (List.map (𝔉.act γ) s) = b s) →
      kuhn (cob b) v = 0)
    (w : List I → ℤ) (nil : w [] = 0) (bd : ∀ s, 𝔉.bd s → w s = 0) (inv : ∀ γ, mv γ o = o → ∀ s, w (List.map (𝔉.act γ) s) = w s)
    (cl : ∀ s, cob w s = 0) (one : kuhn w v = 1) :
    ∃ u : ℤˣ, ∀ (M : Type) [AddCommGroup M] (η : Y → List I → M), IsCoc 𝔉 mv η → top 𝔉 f ℓ η = (u : ℤ) • kuhn (η o) v := by
  choose g hg using tr
  have V := Fn.valid_sys hf.valid h.isSoft.stable
  have m (s) : Pi.single o 1 ∈ (fsSys 𝔉 mv .univ).sub s :=
    Fn.mem_sub.2 ⟨⟨(Set.finite_singleton o).subset Pi.support_single_subset, Set.subset_univ _⟩, fun _ => ok s⟩
  obtain ⟨u, ⟨sec, y, e⟩, -⟩ := hf.top h.isSoft (x := kuhn ((fsSys 𝔉 mv .univ).of · (Pi.single o 1)) v)
    (Kron.kuhn_mem fun s l _ => Sys.of_mem (by omega)) (by
      simp only [map_kuhn, V.d_of (m _)]
      refine cyc _ _ (fun s b => Sys.of_null (Fn.mem_null.2 fun _ => b)) fun γ e s => Eq.trans (congrArg _ (funext fun y => ?_)) (V.of_act γ (m s))
      simp [Pi.single_apply, Equiv.symm_apply_eq, e])
  obtain ⟨k, hk⟩ : ∃ k, ∀ y, u y = k := ⟨u o, fun y => by rw [← hg y]; simpa using congrFun (sec.inv (g y)) (mv (g y) y)⟩
  have key (M : Type) [AddCommGroup M] (η : Y → List I → M) (c : IsCoc 𝔉 mv η) : kuhn (η o) v = k • top 𝔉 f ℓ η := by
    have := congrArg ((fsSys 𝔉 mv .univ).desc fun t a => ∑ᶠ y, a y • η y t) e
    rw [map_add, h.desc_d hf.1 c, hf.1.desc_cls h.isSoft sec (c.isCo _), map_kuhn, add_zero] at this
    refine Eq.trans (Kron.kuhn_congr fun s _ _ => ?_) (this.trans (Eq.trans ?_ (h.map_top hf.1 (zsmulAddGroupHom k) η).symm))
    · rw [(c.isCo _).desc_of (m s), finsum_eq_single _ o] <;> simp +contextual
    · simp [Fib.cls, top, hk, mul_smul]
  have := key ℤ (fun y s => w (s.map (𝔉.act (g y)))) ⟨fun _ => nil, fun _ _ b => bd _ ((Fn.bd_mv hf.valid).2 b), fun γ y t => by
    rw [← inv (g (mv γ y) * γ * (g y)⁻¹) (by nth_rw 1 [← hg y]; simpa using hg _) (t.map (𝔉.act (g y)))]
    simp only [Fn.mv_mv hf.valid, inv_mul_cancel_right], fun y t => by rw [← ArtinSoluble.Z.K.cob_map, cl]⟩
  simp only [inv _ (hg o), one] at this
  obtain ⟨k, rfl⟩ := IsUnit.of_mul_eq_one _ this.symm
  exact ⟨k⁻¹, fun M _ η c => by rw [key M η c, smul_smul, Units.inv_mul, one_smul]⟩

theorem top_rel (hf : 𝔉.IsFam n α good f) (h : IsCocompactLabelling α good mv ℓ) {mv' : Γ →* Equiv.Perm Y'} {ℓ'} (h' : IsCocompactLabelling α good mv' ℓ') (r : Y → Y' → Prop)
    (inv : ∀ γ y z, r (mv γ y) (mv' γ z) ↔ r y z) (A : Y → Finset Y') (B : Y' → Finset Y) (hA : ∀ y z, z ∈ A y ↔ r y z) (hB : ∀ z y, y ∈ B z ↔ r y z)
    {η : Y → List I → M} (c : IsCoc 𝔉 mv η) : IsCoc 𝔉 mv' (fun z t => ∑ y ∈ B z, η y t) ∧
      (top 𝔉 f ℓ fun y t => (A y).card • η y t) = top 𝔉 f ℓ' fun z t => ∑ y ∈ B z, η y t := by
  refine ⟨⟨by simp [c.nil], fun z t b => by simp [c.bd _ t b], fun γ z t => .symm (Finset.sum_equiv (mv γ) (by simp [hB, inv]) (by simp [c.inv])),
    by simp [ArtinSoluble.Z.K.cob_sum, c.closed]⟩, ?_⟩
  let Z := {x : Y × Y' // r x.1 x.2}
  let m : Γ →* Equiv.Perm Z := .mk' (fun γ => Equiv.Perm.subtypePerm ((mv γ).prodCongr (mv' γ)) fun x => inv γ _ _) fun γ δ =>
    Equiv.ext fun x => Subtype.ext (Prod.ext (Equiv.congr_fun (map_mul mv γ δ) _) (Equiv.congr_fun (map_mul mv' γ δ) _))
  have a (y) : ∀ x : Z, x ∈ ({y} ×ˢ A y).subtype _ ↔ x.1.1 = y := fun x => by
    rw [Finset.mem_subtype, Finset.mem_product, Finset.mem_singleton, hA]; exact and_iff_left_of_imp (· ▸ x.2)
  have b (z) : ∀ x : Z, x ∈ (B z ×ˢ {z}).subtype _ ↔ x.1.2 = z := fun x => by
    rw [Finset.mem_subtype, Finset.mem_product, Finset.mem_singleton, hB]; exact and_iff_right_of_imp (· ▸ x.2)
  have := (h'.comp (mv' := m) (·.1.2) (fun _ _ => rfl) fun z => .ofFinset _ (b z)).top_eq hf
    (h.comp (mv' := m) (·.1.1) (fun _ _ => rfl) fun z => .ofFinset _ (a z)) (c.comp (mv' := m) (·.1.1) fun _ _ => rfl)
  rw [h.top_push hf _ _ a, h'.top_push hf _ _ b] at this
  refine Eq.trans (congrArg _ (funext₂ fun y t => .symm ?_)) (this.trans (congrArg _ (funext₂ fun z t => ?_))) <;>
    exact (Finset.sum_subtype_of_mem (fun x : Y × Y' => η x.1 t) (by simp +contextual only [Finset.mem_product, Finset.mem_singleton, hA, hB, implies_true])).trans (by simp)

end ArtinAllFields.Zeta.RankOneMeasure
