import Gln.ArtinConjecture.GaloisFields.Statements.FreeQuotients.FiniteModel
set_option autoImplicit false
open CategoryTheory Matrix
noncomputable section
namespace ArtinGaloisProofs.RetractDataLimit
open ArtinGalois.Fam

section gen
variable {A A' : Type} [CommRing A] [CommRing A'] (g : A →+* A')

def IsReductionAlong₂ {a b : ℕ} (L' : ModuleCat.of A' (Fin a → A') ⟶ ModuleCat.of A' (Fin b → A'))
    (L : ModuleCat.of A (Fin a → A) ⟶ ModuleCat.of A (Fin b → A)) : Prop :=
  ∀ (x' : Fin a → A') (x : Fin a → A), (∀ i, x' i = g (x i)) →
    ∀ i, (L'.hom x' : Fin b → A') i = g ((L.hom x : Fin b → A) i)

variable {a b e : ℕ}

theorem IsReductionAlong₂.comp {L' L} {M' : ModuleCat.of A' (Fin b → A') ⟶ ModuleCat.of A' (Fin e → A')}
    {M : ModuleCat.of A (Fin b → A) ⟶ ModuleCat.of A (Fin e → A)}
    (h : IsReductionAlong₂ g (a := a) L' L) (hM : IsReductionAlong₂ g M' M) : IsReductionAlong₂ g (L' ≫ M') (L ≫ M) :=
  fun x' x hx => hM _ _ (h x' x hx)

theorem IsReductionAlong₂.add {L' L M' M} (h : IsReductionAlong₂ g (a := a) (b := b) L' L) (hM : IsReductionAlong₂ g M' M) : IsReductionAlong₂ g (L' + M') (L + M) :=
  fun x' x hx i => by
    show (L'.hom x' : Fin b → A') i + (M'.hom x' : Fin b → A') i =
      g ((L.hom x : Fin b → A) i + (M.hom x : Fin b → A) i)
    rw [h x' x hx i, hM x' x hx i, map_add]

theorem IsReductionAlong₂.congr {L' M' L} (h : L' = M') (hM : IsReductionAlong₂ g (a := a) (b := b) M' L) : IsReductionAlong₂ g L' L := h.symm ▸ hM

theorem IsReductionAlong₂.zero : IsReductionAlong₂ g (a := a) (b := b) 0 0 := fun _ _ _ _ => (map_zero g).symm

theorem IsReductionAlong₂.id : IsReductionAlong₂ g (a := a) (b := a) (𝟙 _) (𝟙 _) := fun _ _ hx => hx

theorem IsReductionAlong₂.mat (M' : Matrix (Fin b) (Fin a) A') (M : Matrix (Fin b) (Fin a) A) (h : M' = M.map g) :
    IsReductionAlong₂ g (ModuleCat.ofHom M'.mulVecLin) (ModuleCat.ofHom M.mulVecLin) := by
  intro x' x hx i
  obtain rfl : x' = g ∘ x := funext hx
  subst h
  exact (RingHom.map_mulVec g M x i).symm

theorem IsReductionAlong₂.d (rk : ℕ → ℕ) (d' : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A') (dd' : ∀ i, d' (i + 1) * d' i = 0)
    (d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A) (dd : ∀ i, d (i + 1) * d i = 0)
    (h : ∀ i, d' i = (d i).map g) (q r : ℕ) : IsReductionAlong₂ g ((toCC rk d' dd').d q r) ((toCC rk d dd).d q r) := by
  by_cases hr : q + 1 = r
  · subst hr
    rw [show (toCC rk d' dd').d q (q + 1) = ModuleCat.ofHom (d' q).mulVecLin from by simp [toCC],
      show (toCC rk d dd).d q (q + 1) = ModuleCat.ofHom (d q).mulVecLin from by simp [toCC]]
    exact IsReductionAlong₂.mat g _ _ (h q)
  · rw [(toCC rk d' dd').shape q r hr, (toCC rk d dd).shape q r hr]
    exact IsReductionAlong₂.zero g

end gen

section lim
variable {A : Type} [CommRing A] {Ak : ℕ → Type} [∀ k, CommRing (Ak k)] {q : ∀ k, A →+* Ak k}
  {qs : ∀ k, Ak (k + 1) →+* Ak k}

theorem vec_ext (hL : ∀ a : ∀ k, Ak k, (∀ k, qs k (a (k + 1)) = a k) → ∃! x, ∀ k, q k x = a k)
    (hq : ∀ k x, qs k (q (k + 1) x) = q k x) {x y : A} (h : ∀ k, q k x = q k y) : x = y :=
  (hL (fun k => q k y) (fun k => hq k y)).unique h fun _ => rfl

variable {a b : ℕ} (hL : ∀ a : ∀ k, Ak k, (∀ k, qs k (a (k + 1)) = a k) → ∃! x, ∀ k, q k x = a k)
include hL

theorem hom_ext (hq : ∀ k x, qs k (q (k + 1) x) = q k x)
    {f g : ModuleCat.of A (Fin a → A) ⟶ ModuleCat.of A (Fin b → A)}
    (L : ∀ k, ModuleCat.of (Ak k) (Fin a → Ak k) ⟶ ModuleCat.of (Ak k) (Fin b → Ak k))
    (hf : ∀ k, IsReductionAlong₂ (q k) (L k) f) (hg : ∀ k, IsReductionAlong₂ (q k) (L k) g) : f = g := by
  refine ModuleCat.hom_ext (LinearMap.ext fun x => funext fun i => vec_ext hL hq fun k => ?_)
  rw [← hf k _ x (fun _ => rfl) i, ← hg k _ x (fun _ => rfl) i]

theorem exists_hom (L : ∀ k, ModuleCat.of (Ak k) (Fin a → Ak k) ⟶ ModuleCat.of (Ak k) (Fin b → Ak k))
    (h : ∀ k, IsReductionAlong₂ (qs k) (L k) (L (k + 1))) :
    ∃ L0 : ModuleCat.of A (Fin a → A) ⟶ ModuleCat.of A (Fin b → A), ∀ k, IsReductionAlong₂ (q k) (L k) L0 := by
  let N : ∀ k, Matrix (Fin b) (Fin a) (Ak k) := fun k => LinearMap.toMatrix' (L k).hom
  have hN : ∀ i j k, qs k (N (k + 1) i j) = N k i j := fun i j k => by
    simp only [N, LinearMap.toMatrix'_apply]
    exact (h k _ _ (fun l => by by_cases hl : l = j <;> simp [Pi.single_apply, hl]) i).symm
  choose M hM using fun i j => (hL (fun k => N k i j) (hN i j)).exists
  refine ⟨ModuleCat.ofHom (Matrix.of M).mulVecLin, fun k => ?_⟩
  rw [show L k = ModuleCat.ofHom (N k).mulVecLin from
    ModuleCat.hom_ext (Matrix.toLin'_toMatrix' (L k).hom).symm]
  exact IsReductionAlong₂.mat _ _ _ (Matrix.ext fun i j => (hM i j k).symm)

end lim

section cx
variable {A : Type} [CommRing A] {Ak : ℕ → Type} [∀ k, CommRing (Ak k)] {q : ∀ k, A →+* Ak k}
  {qs : ∀ k, Ak (k + 1) →+* Ak k}
  {rk rk' : ℕ → ℕ}
  {d : ∀ i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) A} {dd : ∀ i, d (i + 1) * d i = 0}
  {d' : ∀ i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) A} {dd' : ∀ i, d' (i + 1) * d' i = 0}
  {dk : ∀ k i, Matrix (Fin (rk (i + 1))) (Fin (rk i)) (Ak k)} {ddk : ∀ k i, dk k (i + 1) * dk k i = 0}
  {dk' : ∀ k i, Matrix (Fin (rk' (i + 1))) (Fin (rk' i)) (Ak k)} {ddk' : ∀ k i, dk' k (i + 1) * dk' k i = 0}
  (hL : ∀ a : ∀ k, Ak k, (∀ k, qs k (a (k + 1)) = a k) → ∃! x, ∀ k, q k x = a k)
  (hq : ∀ k x, qs k (q (k + 1) x) = q k x)
  (hd : ∀ k i, dk k i = (d i).map (q k))
include hL hq hd

theorem exists_chain (hd' : ∀ k i, dk' k i = (d' i).map (q k))
    (f : ∀ k, toCC rk (dk k) (ddk k) ⟶ toCC rk' (dk' k) (ddk' k))
    (h : ∀ k t, IsReductionAlong₂ (qs k) ((f k).f t) ((f (k + 1)).f t)) :
    ∃ f0 : toCC rk d dd ⟶ toCC rk' d' dd', ∀ k t, IsReductionAlong₂ (q k) ((f k).f t) (f0.f t) := by
  choose φ hφ using fun t => exists_hom hL (fun k => (f k).f t) (fun k => h k t)
  refine ⟨{ f := φ, comm' := fun t u _ => ?_ }, fun k t => hφ t k⟩
  refine hom_ext hL hq (fun k => (f k).f t ≫ (toCC rk' (dk' k) (ddk' k)).d t u)
    (fun k => (hφ t k).comp _ (IsReductionAlong₂.d (q k) rk' _ _ _ _ (hd' k) t u)) (fun k => ?_)
  exact IsReductionAlong₂.congr _ ((f k).comm t u) ((IsReductionAlong₂.d (q k) rk _ _ _ _ (hd k) t u).comp _ (hφ u k))

theorem exists_homotopy_isReductionAlong {f0 g0 : toCC rk d dd ⟶ toCC rk d dd}
    {f g : ∀ k, toCC rk (dk k) (ddk k) ⟶ toCC rk (dk k) (ddk k)}
    (hf : ∀ k t, IsReductionAlong₂ (q k) ((f k).f t) (f0.f t)) (hg : ∀ k t, IsReductionAlong₂ (q k) ((g k).f t) (g0.f t))
    (H : ∀ k, Homotopy (f k) (g k)) (h : ∀ k t u, IsReductionAlong₂ (qs k) ((H k).hom t u) ((H (k + 1)).hom t u)) :
    ∃ H0 : Homotopy f0 g0, ∀ k t u, IsReductionAlong₂ (q k) ((H k).hom t u) (H0.hom t u) := by
  choose φ hφ using fun t u => exists_hom hL (fun k => (H k).hom t u) (fun k => h k t u)
  refine ⟨{ hom := φ, zero := fun t u hr => ?_, comm := fun t => ?_ }, fun k t u => hφ t u k⟩
  · refine hom_ext hL hq (fun k => (H k).hom t u) (hφ t u) (fun k => ?_)
    exact IsReductionAlong₂.congr _ ((H k).zero t u hr) (IsReductionAlong₂.zero _)
  · refine hom_ext hL hq (fun k => (f k).f t) (fun k => hf k t) (fun k => ?_)
    refine IsReductionAlong₂.congr _ ((H k).comm t) ?_
    exact IsReductionAlong₂.add _ (IsReductionAlong₂.add _ (IsReductionAlong₂.comp _ (IsReductionAlong₂.d (q k) rk _ _ _ _ (hd k) t _) (hφ _ t k))
      (IsReductionAlong₂.comp _ (hφ t _ k) (IsReductionAlong₂.d (q k) rk _ _ _ _ (hd k) _ t))) (hg k t)

end cx

end ArtinGaloisProofs.RetractDataLimit

open ArtinGaloisProofs.RetractDataLimit in
theorem ArtinGalois.Fam.limitRetractOfLimitRing_holds : ArtinGalois.Fam.LimitRetractOfLimitRing := by
  unfold ArtinGalois.Fam.LimitRetractOfLimitRing ArtinGalois.Fam.LimRetF
  intro hlim B D c W0 C n j cc F e he
  let q := fun k => ArtinGalois.Fam.levelQuotientReduction₂ (ArtinGalois.Fam.freeIdeal_le_indexedIdeal D c n j k)
  let qs := fun k => ArtinGalois.Fam.levelQuotientReduction₂ (ArtinGalois.Fam.aK_succ_le_aK D c n j k)
  have hL : ∀ a : ∀ k, ArtinGalois.Fam.LevelWeightDiamondAlgebra D c n ⧸ ArtinGalois.Fam.aK D c n j k, (∀ k, qs k (a (k + 1)) = a k) →
      ∃! x, ∀ k, q k x = a k := hlim B D c n j
  have hq : ∀ k x, qs k (q (k + 1) x) = q k x := fun k x => by
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective x
    rfl
  have hC : ∀ k i, (C.d n i).map (Ideal.Quotient.mk (ArtinGalois.Fam.aK D c n j k)) =
      ((C.d n i).map (Ideal.Quotient.mk (ArtinGalois.Fam.aFree D c n j))).map (q k) := fun k i => by
    rw [Matrix.map_map]; rfl
  have hF : ∀ k i, (F.d i).map (Ideal.Quotient.factor (ArtinGalois.Fam.freeIdeal_le_indexedIdeal D c n j k)) =
      ((F.d i).map (Ideal.Quotient.factor (le_refl (ArtinGalois.Fam.aFree D c n j)))).map (q k) := fun k i => by
    ext a b
    obtain ⟨x, hx⟩ := Ideal.Quotient.mk_surjective (F.d i a b)
    simp only [Matrix.map_apply, ← hx]
    rfl
  obtain ⟨i0, hi⟩ : ∃ i0 : C.base n (Ideal.Quotient.mk (ArtinGalois.Fam.aFree D c n j)) ⟶ F.cx _ le_rfl,
      ∀ k t, IsReductionAlong₂ (q k) ((e k).i.f t) (i0.f t) :=
    exists_chain hL hq hC hF (fun k => (e k).i) (fun k t => (he k).1 t)
  obtain ⟨r0, hr⟩ : ∃ r0 : F.cx _ le_rfl ⟶ C.base n (Ideal.Quotient.mk (ArtinGalois.Fam.aFree D c n j)),
      ∀ k t, IsReductionAlong₂ (q k) ((e k).r.f t) (r0.f t) :=
    exists_chain hL hq hF hC (fun k => (e k).r) (fun k t => (he k).2.1 t)
  obtain ⟨H0, hH⟩ : ∃ H0 : Homotopy (i0 ≫ r0) (𝟙 _), ∀ k t u, IsReductionAlong₂ (q k) ((e k).h.hom t u) (H0.hom t u) :=
    exists_homotopy_isReductionAlong hL hq hC (fun k t => (hi k t).comp _ (hr k t)) (fun k t => IsReductionAlong₂.id _) (fun k => (e k).h)
      (fun k t u => (he k).2.2 t u)
  exact ⟨⟨i0, r0, H0⟩, fun k => ⟨hi k, hr k, hH k⟩⟩
