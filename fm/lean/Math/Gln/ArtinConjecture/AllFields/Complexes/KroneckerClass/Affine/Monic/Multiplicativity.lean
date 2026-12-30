import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.TorusCycle
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Distributions
noncomputable section
namespace ArtinAllFields.Kron.MonicAffineCocycles
open ArtinSoluble.Z.K (Af Pl idem cob cob_map cob_mul)

section
variable {V X V' X' V'' X'' A : Type} [TopologicalSpace X] [TopologicalSpace X'] [CommRing A] {S : Site V X A} {S' : Site V' X' A}
  {c : List V → Set X → A} {n : ℕ}

theorem isCochain_mul (h : S.IsCochain c) (a : A) : S.IsCochain fun s U => a * c s U :=
  ⟨by funext U; simp [h.nil], fun s k => (h.dist s k).const_mul a, fun s U k t d => by simp [h.supp s U k t d],
    fun g m s U k t => by rw [mul_left_comm, h.sym g m s U k t]⟩

theorem isCocycle_mul (h : S.IsCocycle n c) (a : A) : S.IsCocycle n fun s U => a * c s U :=
  ⟨isCochain_mul h.1 a, fun s k => by funext U; simp [h.deg s k], fun s U k t => by rw [cob_mul, h.closed s U k t, mul_zero]⟩

theorem isProd_sign {c'} {c'' : List V'' → Set X'' → A} {f g} (h : S.IsProd S' n c c' c'' f g) (a b d : ℤˣ) :
    S.IsProd S' n (fun s U => (a : ℤ) * c s U) (fun s U => (b : ℤ) * c' s U) (fun s U => (d : ℤ) * c'' s U) f g := by
  obtain ⟨u, h, k, e⟩ := h
  refine ⟨u * a * b * d, _, isCochain_mul k (d : ℤ), fun s U U' m t t' => ?_⟩
  dsimp only
  rw [e s U U' m t t', cob_mul]
  rcases Int.units_eq_one_or a with rfl | rfl <;> rcases Int.units_eq_one_or b with rfl | rfl <;> push_cast <;> ring
end

variable {E J J₁ J₂ A k : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Fintype J₁] [DecidableEq J₁] [Fintype J₂] [DecidableEq J₂]
  [CommRing A] [CommRing k] {P : Set (Pl E)} {χ : Eˣ →* A} {π : A →+* k} {n : ℕ} {U : Set (J → Af E)}

variable (P U) in
def fix : AddSubmonoid (Rat E J) where
  carrier := {t | t.2 = 0 ∧ (pt P t + ·) '' U = U}
  zero_mem' := by simp
  add_mem' {s t} a b := ⟨by simp [a.1, b.1], by
    simpa only [Set.image_image, pt_add, add_assoc] using (congrArg ((pt P s + ·) '' ·) b.2).trans a.2⟩

def base (t : fix P U) : Vx E J := ((1, ⊥), t.1)

theorem allowed_base (s : List (fix P U)) : (aff J P χ).allowed (s.map base) :=
  List.forall_mem_map.2 fun a _ => List.forall_mem_map.2 fun b _ => by simp [along, base, a.2.1, b.2.1]

variable (P π n) in
def Signed (c : List (Vx E J) → Set (J → Af E) → A) : Prop :=
  ∃ U, IsTest .univ U ∧ ∃ (t : Fin n → fix P U) (u : ℤˣ), π (tor (fun s => c (s.map base) U) t) = (u : ℤ)

theorem Signed.isMonic {p : ℕ} {c : List (Vx E J) → Set (J → Af E) → A} (h : Signed P π n c) (ker : ∀ a, π a = 0 → (p : A) ∣ a) :
    ∃ u : ℤˣ, IsMonic P p n (fun s U => (u : ℤ) * c s U) ⊥ := by
  obtain ⟨U, tU, t, u, e⟩ := h
  refine ⟨u, fun i => t i, U, tU, fun i => ⟨by simp [along, (t i).2.1], (t i).2.2⟩, ker _ ?_⟩
  rw [tor, kuhn_map (c · U)] at e
  simp only [base, AddSubmonoid.coe_finset_sum] at e
  dsimp only
  rw [kuhn_mul, map_sub, map_mul, e]
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

section
variable (e : J₁ ⊕ J₂ ≃ J)

theorem sumVec_add {R : Type} [Add R] (x y : (J₁ → R) × (J₂ → R)) : sumVec e (x + y) = sumVec e x + sumVec e y := by
  funext i; simp only [sumVec, Function.comp, Pi.add_apply]; cases e.symm i <;> rfl

def sumRat : Rat E J₁ × Rat E J₂ →+ Rat E J :=
  .mk' (fun t => (sumVec e (t.1.1, t.2.1), sumVec e (t.1.2, t.2.2))) fun s t =>
    Prod.ext (sumVec_add e (s.1.1, s.2.1) (t.1.1, t.2.1)) (sumVec_add e (s.1.2, s.2.2) (t.1.2, t.2.2))

theorem pt_sumRat (t : Rat E J₁ × Rat E J₂) : pt P (sumRat e t) = sumVec e (pt P t.1, pt P t.2) := by
  funext i; simp only [pt, sumRat, AddMonoidHom.mk'_apply, sumVec, Function.comp]; cases e.symm i <;> rfl

theorem sumLinearVertex_bot : sumLinearVertex (K := E) e ((1, ⊥), (1, ⊥)) = (1, ⊥) := by
  refine Prod.ext (Units.ext (by simp [sumLinearVertex, directSumGL])) ((Submodule.eq_bot_iff _).2 fun x h => funext fun i => ?_)
  obtain ⟨i | i, rfl⟩ := e.surjective i
  exacts [congrFun h.1 i, congrFun h.2 i]

def sumHomeo (R : Type) [TopologicalSpace R] : (J₁ → R) × (J₂ → R) ≃ₜ (J → R) :=
  Homeomorph.sumArrowHomeomorphProdArrow.symm.trans (Homeomorph.piCongrLeft (Y := fun _ => R) e.symm).symm

theorem Signed.prod {c₁ c₂} {c : List (Vx E J) → Set (J → Af E) → A} (z₁ : (aff J₁ P χ).IsCocycle 1 c₁) (z₂ : (aff J₂ P χ).IsCochain c₂)
    (prod : (aff J₁ P χ).IsProd (aff J₂ P χ) 1 c₁ c₂ c (sumVertex e) (sumVec e)) (h₁ : Signed P π 1 c₁) (h₂ : Signed P π n c₂) :
    Signed P π (n + 1) c := by
  obtain ⟨U₁, T₁, t₁, u₁, e₁⟩ := h₁
  obtain ⟨U₂, T₂, t₂, u₂, e₂⟩ := h₂
  obtain ⟨u, h, hh, eq⟩ := prod
  obtain ⟨f, hf⟩ : ∃ f : fix P U₁ × fix P U₂ →+ fix P (sumVec e '' U₁ ×ˢ U₂), ∀ t, (f t).1 = sumRat e (t.1.1, t.2.1) := by
    refine ⟨((sumRat e).comp ((fix P U₁).subtype.prodMap (fix P U₂).subtype)).codRestrict _ fun t => ⟨?_, ?_⟩, fun _ => rfl⟩
    · change sumVec e (t.1.1.2, t.2.1.2) = 0
      simp [t.1.2.1, t.2.2.1, sumVec]
    · conv_rhs => rw [← congrArg₂ (· ×ˢ ·) t.1.2.2 t.2.2.2]
      simp only [Set.prod_image_image_eq, Set.image_image, AddMonoidHom.comp_apply, pt_sumRat, ← sumVec_add]; rfl
  refine ⟨sumVec e '' U₁ ×ˢ U₂, (T₁.prod T₂).image (sumHomeo e _) (Set.mapsTo_univ _ _),
    f ∘ Fin.cons (t₁ 0, 0) fun i => (0, t₂ i), u * (u₁ * u₂), ?_⟩
  have ok (s : List (fix P U₁ × fix P U₂)) : ((aff J₁ P χ).prod (aff J₂ P χ)).allowed (s.map (Prod.map base base)) :=
    ⟨by simpa only [List.map_map, Prod.map_fst'] using allowed_base (χ := χ) (s.map Prod.fst),
      by simpa only [List.map_map, Prod.map_snd'] using allowed_base (χ := χ) (s.map Prod.snd)⟩
  have key (s : List (fix P U₁ × fix P U₂)) : c ((s.map f).map base) (sumVec e '' U₁ ×ˢ U₂) =
      (u : ℤ) * (c₁ (((s.take 2).map Prod.fst).map base) U₁ * c₂ (((s.drop 1).map Prod.snd).map base) U₂) +
        cob (fun s => h (s.map (Prod.map base base)) (U₁ ×ˢ U₂)) s := by
    have : base ∘ f = sumVertex e ∘ Prod.map base base := funext fun t => Prod.ext (sumLinearVertex_bot e).symm (hf t)
    simpa only [List.map_map, this, cob_map, ← List.map_take, ← List.map_drop, Prod.map_fst', Prod.map_snd', mul_assoc] using eq _ _ _ (ok s) T₁ T₂
  rw [tor_map]
  simp only [key]
  rw [tor_add, tor_mul, tor_cob, tor_cup (c := fun s : List (fix P U₁) => c₁ (s.map base) U₁) (c' := fun s : List (fix P U₂) => c₂ (s.map base) U₂)]
  · rw [tor, kuhn_one, Finset.sum_empty, Finset.sum_singleton] at e₁
    rw [add_zero, map_mul, map_mul, e₁, e₂]; simp
  · simpa [cob] using z₁.closed _ _ (allowed_base (U := U₁) [0, 0, 0]) T₁
  · intro g s
    rw [← z₂.sym _ (.inr ⟨g.1, rfl⟩) _ _ (allowed_base s) T₂]
    simp only [one_mul, g.2.2, List.map_map]; rfl
  · have left (g : fix P U₁) (s : List (fix P U₁ × fix P U₂)) :
        h ((s.map ((g, 0) + ·)).map (Prod.map base base)) (U₁ ×ˢ U₂) = h (s.map (Prod.map base base)) (U₁ ×ˢ U₂) := by
      rw [← hh.sym _ (.inl ⟨_, .inr ⟨g.1, rfl⟩, rfl⟩) _ _ (ok s) (T₁.prod T₂)]
      simp only [one_mul, Set.prodMap_image_prod, Set.image_id, g.2.2, List.map_map]
      exact congrArg (h · _) (List.map_congr_left fun t _ => Prod.ext rfl (congrArg base (zero_add t.2)))
    intro g s
    rw [← left g.1 s, ← hh.sym _ (.inr ⟨_, .inr ⟨g.2.1, rfl⟩, rfl⟩) _ _ (ok (s.map ((g.1, 0) + ·))) (T₁.prod T₂)]
    simp only [one_mul, Set.prodMap_image_prod, Set.image_id, g.2.2.2, List.map_map]
    exact congrArg (h · _) (List.map_congr_left fun t _ => Prod.ext rfl (congrArg (fun x => base (g.2 + x)) (zero_add t.2).symm))
end

end ArtinAllFields.Kron.MonicAffineCocycles
