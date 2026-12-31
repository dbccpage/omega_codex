import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Duality.LimitFields

namespace ArtinAllFields.AppS.SelmerObstruction
open ArtinSoluble DiscreteCohomology Dual Function
variable {p : ℕ} [Fact p.Prime] {K : LimitField p} {S : Set (Place p)} {σ : Type} [Fintype σ] {v : σ → Place p}
  {R R' M M' A Λ C W Q : Type} [Ring R] [Ring R'] [AddCommGroup M] [Module R M] [AddCommGroup M'] [Module R' M']
  [AddCommGroup A] [AddCommGroup Λ] [AddCommGroup C] [AddCommGroup W] [AddCommGroup Q]
  {ρ : Representation R K.toSubgroup M} {ρ' : Representation R' K.toSubgroup M'} {B : M →+ M' →+ A}

theorem index_flip_le [Finite A] [IsAddCyclic A] [Finite C] (β : Λ →+ C →+ A) : β.flip.ker.index ≤ β.ker.index := by
  have : Finite (C →+ A) := DFunLike.finite _
  have : Finite (β.range →+ A) := DFunLike.finite _
  have e : β.flip.ker = β.range.subtype.flip.ker := by ext; simp [AddMonoidHom.ext_iff, -AddMonoidHom.mem_range]; exact ⟨fun h _ ⟨l, e⟩ => e ▸ h l, fun h l => h _ ⟨l, rfl⟩⟩
  rw [e, AddSubgroup.index_ker, AddSubgroup.index_ker]
  exact (AddSubgroup.card_le_card_addGroup _).trans PoitouTate₃.card_hom_le

theorem pair_congr (w : Place p) {B' : W →+ Q →+ A} {x : K.toSubgroup → M} {y x' y'} (e : ∀ a b, B (x a) (y b) = B' (x' a) (y' b)) :
    pair w B x y = pair w B' x' y' := congrArg (inv w) (funext₂ fun a b => by simp only [cupOneOne, map_sub, e])

omit [Fact p.Prime] in
theorem z1_map {H : Subgroup (𝔾 p)} {x} (h : x ∈ Z1 ρ H) (f : M →+ M') (e : ∀ g m, f (ρ g m) = ρ' g (f m)) :
    (fun g => f (x g)) ∈ Z1 ρ' H :=
  ⟨h.1.comp₂ h.1 fun a _ => f a, fun a b ha hb => by simp only [h.2 a b ha hb, map_add, e]⟩

variable (S v ρ) in
def FramedSelmerCocycles (l : Λ →+ σ → K.toSubgroup → M) : AddSubgroup ((K.toSubgroup → M) × (σ → M) × Λ) where
  carrier := {x | x.1 ∈ Z1S ρ S ∧ ∀ i (g : K.toSubgroup), ↑g ∈ (v i).D → x.1 g = l x.2.2 i g + (ρ g (x.2.1 i) - x.2.1 i)}
  zero_mem' := ⟨zero_mem _, by simp⟩
  add_mem' x y := ⟨add_mem x.1 y.1, fun i g h => by simp [x.2 i g h, y.2 i g h]; abel⟩
  neg_mem' x := ⟨neg_mem x.1, fun i g h => by simp [x.2 i g h]; abel⟩

variable (S v ρ' B) in
def Orth (l : Λ →+ σ → K.toSubgroup → M) : Set (Z1S ρ' S) := {y | ∀ x, ∑ i, pair (v i) B (l x i) y.1 = 0}

theorem finite_framedSelmerCocycles [Finite Λ] (hS : IsLevel K S) (h : IsFin p ρ) (l : Λ →+ σ → K.toSubgroup → M) : Finite (FramedSelmerCocycles S v ρ l) :=
  have := h.finite; have := finite_Z1S h hS.toIsPrimeSet
  .of_injective (fun x => ((⟨x.1.1, x.2.1⟩ : Z1S ρ S), x.1.2)) fun _ _ e => Subtype.ext (Prod.ext congr($(e).1.1) congr($(e).2))

variable (hK : TotallyComplex K.toSubgroup) (hS : IsLevel K S) (hv : IsReps K S v)
include hK hS hv

theorem greenbergWiles_card_framedSelmerCocycles [Finite Λ] (hB : IsDual ρ ρ' B) (hu : ∀ w ∉ S, TrivialOn ρ w.I) (l : Λ →+ σ → K.toSubgroup → M)
    (hl : ∀ x i, l x i ∈ Z1 ρ (v i).D) :
    Nat.card (FramedSelmerCocycles S v ρ l) * Nat.card M ^ (∑ i, pDeg K (v i)) =
      Nat.card M ^ (K.toSubgroup.index / 2) * (Nat.card Λ * Nat.card (Orth S v ρ' B l)) := by
  classical
  have := hB.pt.finiteA; have := hB.cyclic; have := finite_Z1S hB.right hS.toIsPrimeSet
  have P := hB.toIsPairing
  have z (y : Z1S ρ' S) (i) : y.1 ∈ Z1 ρ' (v i).D := Z1_anti le_top y.2.1
  obtain ⟨β, hβ⟩ : ∃ β : Λ →+ Z1S ρ' S →+ A, ∀ x y, β x y = ∑ i, pair (v i) B (l x i) y.1 :=
    ⟨.mk' (fun x => .mk' (fun y => ∑ i, pair (v i) B (l x i) y.1) fun y y' => by
      simp only [Submodule.coe_add, pair_add_right P (hl _ _) (z _ _) (z _ _), Finset.sum_add_distrib]) fun x x' => by
      ext y; simp [pair_add_left P (hl _ _) (hl _ _) (z _ _), Finset.sum_add_distrib], fun _ _ => rfl⟩
  let f : FramedSelmerCocycles S v ρ l →+ Λ := .mk' (·.1.2.2) fun _ _ => rfl
  have r : f.range = β.ker := by
    refine le_antisymm ?_ fun x hx => ?_
    · rintro _ ⟨x, rfl⟩
      refine AddMonoidHom.ext fun y => (hβ _ _).trans (.trans (Finset.sum_congr rfl fun i _ => ?_) (sum_pair hK hS hv P x.2.1 y.2))
      have b : x.1.1 - l (f x) i ∈ B1 ρ (v i).D := ⟨x.1.2.1 i, fun g hg => sub_eq_of_eq_add' (x.2.2 i g hg)⟩
      have := pair_add_left P (B1_le_Z1 hB.left.smooth b) (hl (f x) i) (z y i)
      rwa [sub_add_cancel, pair_eq_zero_left P b (z y i), zero_add, eq_comm] at this
    obtain ⟨h, zh, b⟩ := exists_global hK hS hv hB hu (l x) (hl x) fun y hy => (hβ x ⟨y, hy⟩).symm.trans (DFunLike.congr_fun hx _)
    choose m hm using b
    exact ⟨⟨(h, m, x), zh, fun i g hg => eq_add_of_sub_eq' (hm i g hg)⟩, rfl⟩
  have k : Nat.card (Pairs ρ S v .univ) = Nat.card f.ker := Nat.card_congr
    { toFun x := ⟨⟨(x.1.1, fun i => x.1.2 ⟨i, Finset.mem_univ i⟩, 0), x.2.1, fun i g hg => by simpa using x.2.2 ⟨i, Finset.mem_univ i⟩ g hg⟩, rfl⟩
      invFun x := ⟨(x.1.1.1, fun i => x.1.1.2.1 i), x.1.2.1, fun i g hg => by simpa [show x.1.1.2.2 = 0 from x.2] using x.1.2.2 i g hg⟩
      left_inv _ := rfl
      right_inv x := Subtype.ext (Subtype.ext (Prod.ext rfl (Prod.ext rfl (Eq.symm x.2)))) }
  have e : Nat.card (Pairs ρ' S v ∅) = Nat.card (Z1S ρ' S) := Nat.card_eq_of_bijective (fun x => ⟨x.1.1, x.2.1⟩)
    ⟨fun _ _ h => Subtype.ext (Prod.ext congr($(h).1) (Subsingleton.elim _ _)), fun y => ⟨⟨(y.1, 0), y.2, fun i => isEmptyElim i⟩, rfl⟩⟩
  have o : Nat.card (Orth S v ρ' B l) = Nat.card β.flip.ker :=
    Nat.card_congr (.subtypeEquivRight fun y => by simp [Orth, AddMonoidHom.ext_iff, hβ])
  have c := card_pairs hK hS hv hB hu .univ
  rw [Finset.compl_univ, e, k, ← β.flip.ker.card_mul_index, (index_flip_le β).antisymm (index_flip_le β.flip)] at c
  rw [← f.ker.card_mul_index, AddSubgroup.index_ker, r, mul_right_comm, c, o, ← β.ker.card_mul_index]
  ring

theorem exists_lift [Finite Λ] [Finite C] {τ : Representation ℤ K.toSubgroup W} {τ' : Representation ℤ K.toSubgroup (W →+ A)}
    {κ : Representation ℤ K.toSubgroup Q} {κ' : Representation ℤ K.toSubgroup (Q →+ A)}
    (dM : IsDual ρ ρ' B) (dW : IsDual τ τ' .eval) (dQ : IsDual κ κ' .eval)
    (uM : ∀ w ∉ S, TrivialOn ρ w.I) (uW : ∀ w ∉ S, TrivialOn τ w.I) (uQ : ∀ w ∉ S, TrivialOn κ w.I)
    {ι : M →+ W} {π : W →+ Q} (eι : ∀ g m, ι (ρ g m) = τ g (ι m)) (eπ : ∀ g m, π (τ g m) = κ g (π m))
    (inj : Injective ι) (ex : Exact ι π) (sur : Surjective π)
    (l : Λ →+ σ → K.toSubgroup → M) (hl : ∀ x i, l x i ∈ Z1 ρ (v i).D) (μ : C →+ σ → K.toSubgroup → W) (hμ : ∀ x i, μ x i ∈ Z1 τ (v i).D)
    (lift : ∀ y : Orth S v ρ' B l, ∃ Y : Z1S τ' S, (∀ g m, Y.1 g (ι m) = B m (y.1.1 g)) ∧ ∀ s i, pair (v i) .eval (μ s i) Y.1 = 0)
    {h} (zh : h ∈ Z1S κ S) (s : C) (hs : ∀ i g, h g = π (μ s i g)) :
    ∃ H ∈ Z1S τ S, (∀ g, π (H g) = h g) ∧ ∃ x, ∀ i, ∃ m, ∀ g : K.toSubgroup, ↑g ∈ (v i).D → H g = ι (l x i g + (ρ g m - m)) + μ s i g := by
  obtain ⟨lW, eW⟩ : ∃ lW : Λ × C →+ σ → K.toSubgroup → W, ∀ x i, lW x i = (fun g => ι (l x.1 i g)) + μ x.2 i :=
    ⟨(((ι.compLeft _).compLeft _).comp l).coprod μ, fun _ _ => rfl⟩
  obtain ⟨lQ, eQ⟩ : ∃ lQ : C →+ σ → K.toSubgroup → Q, ∀ x i, lQ x i = fun g => π (μ x i g) :=
    ⟨((π.compLeft _).compLeft _).comp μ, fun _ _ => rfl⟩
  have πι := ex.apply_apply_eq_zero
  have zW (x i) : lW x i ∈ Z1 τ (v i).D := eW x i ▸ add_mem (z1_map (hl _ _) ι eι) (hμ _ _)
  have := finite_framedSelmerCocycles (v := v) hS dM.left l; have := finite_framedSelmerCocycles (v := v) hS dW.left lW; have := finite_framedSelmerCocycles (v := v) hS dQ.left lQ
  have o : Nat.card (Orth S v ρ' B l) * Nat.card (Orth S v κ' .eval lQ) ≤ Nat.card (Orth S v τ' .eval lW) := by
    have := finite_Z1S dW.right hS.toIsPrimeSet
    choose Y hY oY using lift
    have up (z : Z1S κ' S) : (fun g => (z.1 g).comp π) ∈ Z1S τ' S := by
      refine ⟨z1_map z.2.1 (.compHom' π) fun g f => AddMonoidHom.ext fun x => ?_, fun w hw g hg => by simp [z.2.2 w hw g hg]⟩
      obtain ⟨x, rfl⟩ := (τ.apply_bijective g).2 x
      exact (congrArg (κ' g f) (eπ g x)).trans ((dQ.equiv g (π x) f).trans (dW.equiv g x (f.comp π)).symm)
    rw [← Nat.card_prod]
    refine Nat.card_le_card_of_injective (fun y => ⟨⟨_, add_mem (Y y.1).2 (up y.2)⟩, fun x => ?_⟩) fun a b e => ?_
    · refine .trans (Finset.sum_congr rfl fun i _ => ?_) (show ∑ i, (_ + _) = _ by rw [Finset.sum_add_distrib, y.1.2 x.1, y.2.2 x.2, add_zero] :
        ∑ i, (pair (v i) B (l x.1 i) y.1.1.1 + pair (v i) .eval (lQ x.2 i) y.2.1.1) = 0)
      rw [pair_add_right dW.toIsPairing (zW _ _) (Z1_anti le_top (Y _).2.1) (Z1_anti le_top (up _).1)]
      refine congrArg₂ _ ?_ (pair_congr _ (by simp [eW, eQ, πι]))
      rw [eW, pair_add_left dW.toIsPairing (z1_map (hl _ _) ι eι) (hμ _ _) (Z1_anti le_top (Y _).2.1), oY, add_zero]
      exact pair_congr _ fun _ _ => hY _ _ _
    have e (g x) : (Y a.1).1 g x + a.2.1.1 g (π x) = (Y b.1).1 g x + b.2.1.1 g (π x) := congr($(e).1.1 g x)
    have e₁ : a.1 = b.1 := Subtype.ext (Subtype.ext (funext fun g => sub_eq_zero.1 (dM.sepRight _ fun m => by
      simpa [hY, πι, sub_eq_zero] using e g (ι m))))
    exact Prod.ext e₁ (Subtype.ext (Subtype.ext (funext fun g => AddMonoidHom.ext (sur.forall.2 fun x => by simpa [e₁] using e g x))))
  have c : Nat.card (FramedSelmerCocycles S v ρ l) * Nat.card (FramedSelmerCocycles S v κ lQ) ≤ Nat.card (FramedSelmerCocycles S v τ lW) := by
    have := dW.left.finite
    have n : Nat.card W = Nat.card M * Nat.card Q := by
      rw [← π.ker.card_mul_index, AddSubgroup.index_ker, π.range_eq_top.2 sur, AddSubgroup.card_top, ex.addMonoidHom_ker_eq,
        Nat.card_congr (AddMonoidHom.ofInjective inj).toEquiv]
    refine Nat.le_of_mul_le_mul_right ?_ (pow_pos (Nat.card_pos (α := W)) (∑ i, pDeg K (v i)))
    rw [greenbergWiles_card_framedSelmerCocycles hK hS hv dW uW lW zW, n, mul_pow, mul_mul_mul_comm, greenbergWiles_card_framedSelmerCocycles hK hS hv dM uM l hl,
      greenbergWiles_card_framedSelmerCocycles hK hS hv dQ uQ lQ fun x i => eQ x i ▸ z1_map (hμ x i) π eπ, Nat.card_prod]
    exact le_trans (le_of_eq (by ring)) (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ o))
  let F : FramedSelmerCocycles S v τ lW →+ FramedSelmerCocycles S v κ lQ := .mk' (fun x => ⟨(fun g => π (x.1.1 g), fun i => π (x.1.2.1 i), x.1.2.2.2),
    ⟨z1_map x.2.1.1 π eπ, fun w hw g hg => by simp [x.2.1.2 w hw g hg]⟩, fun i g hg => by simp [x.2.2 i g hg, eW, eQ, πι, eπ]⟩)
    fun _ _ => Subtype.ext (Prod.ext (funext fun _ => map_add π _ _) (Prod.ext (funext fun _ => map_add π _ _) rfl))
  obtain ⟨r, hr⟩ : ∃ r : W → M, ∀ x, π x = 0 → ι (r x) = x := ⟨invFun ι, fun x h => invFun_eq ((ex x).1 h)⟩
  have k : Nat.card F.ker ≤ Nat.card (FramedSelmerCocycles S v ρ l) := by
    have e (x : F.ker) : F x = 0 := x.2
    have e₁ (x : F.ker) (g) := hr (x.1.1.1 g) congr($(e x).1.1 g)
    have e₂ (x : F.ker) (i) := hr (x.1.1.2.1 i) congr($(e x).1.2.1 i)
    have e₃ (x : F.ker) : x.1.1.2.2.2 = 0 := congr($(e x).1.2.2)
    refine Nat.card_le_card_of_injective (fun x => ⟨(fun g => r (x.1.1.1 g), fun i => r (x.1.1.2.1 i), x.1.1.2.2.1),
      ⟨⟨x.1.2.1.1.1.comp₂ x.1.2.1.1.1 fun a _ => r a, fun a b ha hb => inj ?_⟩, fun w hw g hg => inj ?_⟩, fun i g hg => inj ?_⟩) fun a b h => ?_
    · simpa only [map_add, eι, e₁] using x.1.2.1.1.2 a b ha hb
    · simpa only [map_zero, e₁] using x.1.2.1.2 w hw g hg
    · simpa only [map_add, map_sub, eι, e₁, e₂, eW, e₃, map_zero, Pi.zero_apply, add_zero] using x.1.2.2 i g hg
    exact Subtype.ext (Subtype.ext (Prod.ext (funext fun g => (e₁ a g).symm.trans (.trans congr(ι ($(h).1.1 g)) (e₁ b g)))
      (Prod.ext (funext fun i => (e₂ a i).symm.trans (.trans congr(ι ($(h).1.2.1 i)) (e₂ b i)))
      (Prod.ext congr($(h).1.2.2) ((e₃ a).trans (e₃ b).symm)))))
  rw [← F.ker.card_mul_index, AddSubgroup.index_ker] at c
  obtain ⟨x, e⟩ := F.range_eq_top.1 (AddSubgroup.eq_top_of_le_card _ (Nat.le_of_mul_le_mul_left (c.trans (Nat.mul_le_mul_right _ k)) Nat.card_pos))
    ⟨(h, 0, s), zh, fun i g _ => by simp [eQ, hs i]⟩
  refine ⟨x.1.1, x.2.1, fun g => congr($(e).1.1 g), x.1.2.2.1, fun i => ⟨r (x.1.2.1 i), fun g hg => ?_⟩⟩
  simp only [x.2.2 i g hg, eW, map_add, map_sub, eι, hr (x.1.2.1 i) congr($(e).1.2.1 i), show x.1.2.2.2 = s from congr($(e).1.2.2), Pi.add_apply]
  abel

end ArtinAllFields.AppS.SelmerObstruction
