import Gln.ArtinConjecture.AllFields.GammaSpaces.Simplicial.DiagonalLemma
import Gln.ArtinConjecture.AllFields.BaseChange.LefschetzCongruence.Lefschetz.FreeComplexes
open CategoryTheory Limits Simplicial Opposite MonoidalCategory AlgebraicTopology AlgebraicTopology.DoldKan ArtinAllFields.Tr Filter
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel.Dual

section DK
variable {C : Type*} [Category* C] [Abelian C] {X Y : SimplicialObject C}

abbrev AlternatingFaceComplex : SimplicialObject C ⥤ ChainComplex C ℕ := alternatingFaceMapComplex C

local instance instIsEquivalenceKaroubiSimplicialObjectChainComplexNatN₂ : (N₂ (C := C)).IsEquivalence := (Preadditive.DoldKan.equivalence (C := C)).isEquivalence_functor

lemma doldKan_naturality (f : X ⟶ Y) : AlternatingFaceComplex.map f ≫ PInfty = PInfty ≫ AlternatingFaceComplex.map f := (natTransPInfty C).naturality f

lemma doldKan_ext {f g : X ⟶ Y} (h : PInfty ≫ AlternatingFaceComplex.map f = PInfty ≫ AlternatingFaceComplex.map g) : f = g :=
  (Functor.Faithful.of_iso (toKaroubiCompN₂IsoN₁ (C := C))).map_injective (Idempotents.Karoubi.hom_ext _ _ h)

lemma doldKan_full (g : AlternatingFaceComplex.obj X ⟶ AlternatingFaceComplex.obj Y) : ∃ f : X ⟶ Y, PInfty ≫ AlternatingFaceComplex.map f = PInfty ≫ g ≫ PInfty := by
  obtain ⟨f, hf⟩ := (Functor.Full.of_iso (toKaroubiCompN₂IsoN₁ (C := C))).map_surjective (X := X) (Y := Y)
    ⟨PInfty ≫ g ≫ PInfty, by simp [N₁]⟩
  exact ⟨f, congrArg (·.f) hf⟩

def doldKanHomotopy {f g : AlternatingFaceComplex.obj X ⟶ AlternatingFaceComplex.obj Y} (h : PInfty ≫ f = PInfty ≫ g ≫ PInfty) : Homotopy f g :=
  ((homotopyPInftyToId X).compRightId f).symm.trans <| (Homotopy.ofEq h).trans <|
    ((homotopyPInftyToId X).compRightId _).trans ((homotopyPInftyToId Y).compLeftId g)

lemma doldKan_full_up_to_homotopy (g : AlternatingFaceComplex.obj X ⟶ AlternatingFaceComplex.obj Y) : ∃ f : X ⟶ Y, Nonempty (Homotopy (AlternatingFaceComplex.map f) g) := (doldKan_full g).imp fun _ h => ⟨doldKanHomotopy h⟩

lemma doldKan_nullHomotopic (f : X ⟶ Y) (s : ∀ i j, (AlternatingFaceComplex.obj X).X i ⟶ (AlternatingFaceComplex.obj Y).X j) (h : AlternatingFaceComplex.map f = Homotopy.nullHomotopicMap s) :
    Nonempty (SimplicialObjectHomotopy 0 f) := by
  let t : ∀ i j, (AlternatingFaceComplex.obj X).X i ⟶ (AlternatingFaceComplex.obj (DiagonalLemma.dec.op ⋙ Y)).X j := fun i j => s i j ≫ Y.σ (n := j) 0
  obtain ⟨g, hg⟩ := doldKan_full (Homotopy.nullHomotopicMap t)
  have key {Z} (u : DiagonalLemma.dec.op ⋙ Y ⟶ Z) :
      PInfty ≫ AlternatingFaceComplex.map (g ≫ u) = PInfty ≫ Homotopy.nullHomotopicMap (fun i j => t i j ≫ (AlternatingFaceComplex.map u).f j) ≫ PInfty := by
    rw [Functor.map_comp, reassoc_of% hg, ← doldKan_naturality, ← Homotopy.nullHomotopicMap_comp, Category.assoc]
  have h1 : g ≫ DiagonalLemma.pr Y = f := doldKan_ext <| by
    have : (fun i j => t i j ≫ (AlternatingFaceComplex.map (DiagonalLemma.pr Y)).f j) = s := funext₂ fun i j =>
      (Category.assoc _ _ _).trans ((congrArg (s i j ≫ ·) (Y.δ_comp_σ_self (n := j) (i := 0))).trans (Category.comp_id _))
    rw [key, this, ← h, doldKan_naturality, PInfty_idem_assoc]
  have h2 {Z : C} (u : DiagonalLemma.dec.op ⋙ Y ⟶ (Functor.const _).obj Z) : g ≫ u = 0 := by
    have d : (AlternatingFaceComplex.obj ((Functor.const _).obj Z)).d 1 0 = 0 := (AlternatingFaceMapComplex.obj_d_eq _ 0).trans (by simp [SimplicialObject.δ])
    have e := HomologicalComplex.congr_hom (key u) 0
    simp only [HomologicalComplex.comp_f] at e
    rw [Homotopy.nullHomotopicMap_f_of_not_rel_left (k₁ := 1) (by simp) (by simp), d, comp_zero, zero_comp, comp_zero] at e
    have e : (g ≫ u).app (op ⦋0⦌) = 0 := (Category.id_comp _).symm.trans e
    refine NatTrans.ext (funext fun n => ?_)
    have := (g ≫ u).naturality (SimplexCategory.const ⦋0⦌ n.unop 0).op
    rw [e, comp_zero] at this
    exact (Category.comp_id _).symm.trans this.symm
  have T := (DiagonalLemma.htpy Y).conj g (DiagonalLemma.pr Y)
  rw [Category.id_comp, h1, Category.assoc, reassoc_of% h2, zero_comp] at T
  exact ⟨T⟩

lemma doldKan_homotopy {f g : X ⟶ Y} (h : Homotopy (AlternatingFaceComplex.map f) (AlternatingFaceComplex.map g)) : Nonempty (SimplicialObjectHomotopy f g) := by
  obtain ⟨T⟩ := doldKan_nullHomotopic (g - f) h.symm.hom (HomologicalComplex.hom_ext _ _ fun i => sub_eq_of_eq_add (h.symm.comm i))
  exact ⟨fun n α => T.h n α + f.app n, by simp [T.nat], by simp [T.h₀], by simp [T.h₁]⟩

lemma P_step {m a q : ℕ} (h : m = a + q) : ∃ (i : Fin (m + 2)) (j : Fin (m + 1)),
    (P (X := X) (q + 1)).f (m + 1) = (P q).f (m + 1) - (P q).f (m + 1) ≫ X.δ i ≫ X.σ j ∧
    (P q).f (m + 1) ≫ X.δ i ≫ (P q).f m = (P q).f (m + 1) ≫ X.δ i ∧ (P q).f m ≫ X.σ j ≫ (P q).f (m + 1) ≫ X.δ i = (P q).f m := by
  have e : X.σ (⟨a, by omega⟩ : Fin (m + 1)) ≫ X.δ ⟨a + 1, by omega⟩ = 𝟙 _ := X.δ_comp_σ_succ' rfl
  refine ⟨⟨a + 1, by omega⟩, ⟨a, by omega⟩, ?_, ?_⟩
  · rw [P_succ, Preadditive.comp_add, Category.comp_id, HomologicalComplex.add_f_apply, HomologicalComplex.comp_f,
      (HigherFacesVanish.of_P q m).comp_Hσ_eq h, sub_eq_add_neg]
  rcases m with _ | m
  · obtain rfl : q = 0 := by omega
    simp only [P_zero, HomologicalComplex.id_f]
    exact ⟨congrArg _ (Category.comp_id _), (Category.id_comp _).trans ((congrArg _ (Category.id_comp _)).trans e)⟩
  constructor
  · rw [← Category.assoc]
    refine HigherFacesVanish.comp_P_eq_self fun j hj => ?_
    have := X.δ_comp_δ (n := m) (i := ⟨a + 1, by omega⟩) (j := j.succ) (by simp [Fin.le_def]; omega)
    rw [Category.assoc]
    refine (congrArg (_ ≫ ·) this.symm).trans ?_
    rw [← Category.assoc, HigherFacesVanish.of_P q (m + 1) j.succ (by simp; omega), zero_comp]
  · have := ((HigherFacesVanish.of_P (X := X) q m).comp_σ h).comp_P_eq_self
    rw [Category.assoc] at this
    rw [reassoc_of% this, e]; exact Category.comp_id _

end DK

variable {Λ : Type} [CommRing Λ]

abbrev SimplicialModule₂ (Λ : Type) [CommRing Λ] := SimplicialObject (ModuleCat.{0} Λ)

def IsFiniteFree (V : ModuleCat.{0} Λ) : Prop := Module.Free Λ V ∧ Module.Finite Λ V

def trc {V : ModuleCat.{0} Λ} : (V ⟶ V) →+ Λ := .mk' (fun f => LinearMap.trace Λ V f.hom) fun _ _ => map_add _ _ _

lemma moduleTrace_comp_comm {V V' : ModuleCat.{0} Λ} (h : IsFiniteFree V) (h' : IsFiniteFree V') (f : V ⟶ V') (g : V' ⟶ V) : trc (f ≫ g) = trc (g ≫ f) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := h, h'
  exact LinearMap.trace_comp_comm' f.hom g.hom

section complexes
variable {S S' : ChainComplex (ModuleCat.{0} Λ) ℕ}

def alternatingTrace (f : S ⟶ S) : Λ := ∑ᶠ i : ℕ, (-1) ^ i * trc (f.f i)

lemma alternatingTrace_eq (f : S ⟶ S) {d : ℕ} (h : ∀ i, d ≤ i → f.f i = 0) : alternatingTrace f = ∑ i ∈ .range d, (-1) ^ i * trc (f.f i) :=
  finsum_eq_sum_of_support_subset _ (Function.support_subset_iff'.2 fun i hi => by simp [h i (by simpa using hi)])

lemma alternatingTrace_comm (h : ∀ i, IsFiniteFree (S.X i)) (h' : ∀ i, IsFiniteFree (S'.X i)) (f : S ⟶ S') (g : S' ⟶ S) : alternatingTrace (f ≫ g) = alternatingTrace (g ≫ f) :=
  finsum_congr fun i => congrArg _ (moduleTrace_comp_comm (h i) (h' i) _ _)

lemma alternatingTrace_htpy (hS : ∀ i, IsFiniteFree (S.X i)) (π : S ⟶ S) {d : ℕ} (h : ∀ i, d ≤ i → π.f i = 0) {f g : S ⟶ S} (T : Homotopy f g) :
    alternatingTrace (π ≫ f) = alternatingTrace (π ≫ g) := by
  have key {f g : S ⟶ S} (T : Homotopy f g) (d : ℕ) : ∑ i ∈ .range (d + 1), (-1) ^ i * trc (f.f i) =
      (-1) ^ d * trc (T.hom d (d + 1) ≫ S.d (d + 1) d) + ∑ i ∈ .range (d + 1), (-1) ^ i * trc (g.f i) := by
    induction' d with d ih
    · rw [Finset.sum_range_one, T.comm, Homotopy.dNext_zero_chainComplex, Homotopy.prevD_chainComplex]; simp
    · rw [Finset.sum_range_succ, ih, Finset.sum_range_succ _ (d + 1), T.comm, Homotopy.dNext_succ_chainComplex,
        Homotopy.prevD_chainComplex, map_add, map_add, moduleTrace_comp_comm (hS _) (hS _) (S.d _ _)]
      ring
  have z (f : S ⟶ S) := alternatingTrace_eq (π ≫ f) (d := d + 1) fun i hi => by simp [h i (by omega)]
  rw [z, z, key (T.compLeft π)]
  simp [h d le_rfl]

end complexes

structure Perf (L : SimplicialModule₂ Λ) : Prop where
  ff : ∀ n, IsFiniteFree (L.obj n)
  dim : ∃ d, ∀ m (Z : Type) [AddCommGroup Z] [Module Λ Z] (f : L.obj (op m) →ₗ[Λ] Z),
    (∀ n (α : m ⟶ n) x, n.len ≤ d → f (L.map α.op x) = 0) → f = 0

def Bdd (L : SimplicialModule₂ Λ) : Prop := (∀ n, IsFiniteFree (L.obj n)) ∧ ∃ d, ∀ i, d ≤ i → (PInfty (X := L)).f i = 0

variable {L L' : SimplicialModule₂ Λ}

lemma Perf.bdd (h : Perf L) : Bdd L := by
  obtain ⟨d, hd⟩ := h.dim
  refine ⟨h.ff, d + 1, fun i hi => ModuleCat.hom_ext (hd _ _ _ fun n α x hn => ?_)⟩
  exact ConcreteCategory.congr_hom (degeneracy_comp_PInfty L i α fun _ => by have := SimplexCategory.len_le_of_mono α; simp at this; omega) x

lemma Perf.tensor (h : Perf L) (h' : Perf L') : Bdd (L ⊗ L') := by
  obtain ⟨⟨d, hd⟩, d', hd'⟩ := h.dim, h'.dim
  refine ⟨fun n => ?_, d + d' + 1, fun i hi => ModuleCat.hom_ext <| TensorProduct.curry_injective <|
    hd _ _ _ fun n α x hn => hd' _ _ _ fun n' β y hn' => ?_⟩
  · obtain ⟨⟨_, _⟩, _, _⟩ := h.ff n, h'.ff n
    exact ⟨inferInstanceAs (Module.Free Λ (TensorProduct Λ _ _)), inferInstanceAs (Module.Finite Λ (TensorProduct Λ _ _))⟩
  obtain ⟨i, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by omega⟩
  obtain ⟨t, h1, h2⟩ : ∃ t : Fin (i + 1), α.toOrderHom t.castSucc = α.toOrderHom t.succ ∧ β.toOrderHom t.castSucc = β.toOrderHom t.succ := by
    by_contra! H
    have (t : Fin (i + 2)) : t.1 ≤ (α.toOrderHom t).1 + (β.toOrderHom t).1 := by
      induction' t using Fin.induction with t ih
      · exact Nat.zero_le _
      have h1 := α.toOrderHom.monotone t.castSucc_le_succ
      have h2 := β.toOrderHom.monotone t.castSucc_le_succ
      have := H t
      simp only [Fin.val_succ, Fin.val_castSucc] at ih ⊢
      omega
    have := this (Fin.last _)
    rw [Fin.val_last] at this
    omega
  obtain ⟨α, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' α t h1
  obtain ⟨β, rfl⟩ := SimplexCategory.eq_σ_comp_of_not_injective' β t h2
  rw [op_comp, op_comp, L.map_comp, L'.map_comp]
  exact ConcreteCategory.congr_hom (σ_comp_PInfty (L ⊗ L') t) (L.map α.op x ⊗ₜ L'.map β.op y)

def str (f : L ⟶ L) : Λ := alternatingTrace (PInfty ≫ AlternatingFaceComplex.map f)

lemma trace_app_eq_sum_choose (h : ∀ n, IsFiniteFree (L.obj n)) (f : L ⟶ L) (m : ℕ) :
    trc (f.app (op ⦋m⦌)) = ∑ k ∈ .range (m + 1), (m.choose k : Λ) * trc ((PInfty ≫ AlternatingFaceComplex.map f).f k) := by
  let τ (q m : ℕ) : Λ := trc ((P q).f m ≫ f.app (op ⦋m⦌))
  have step (a q : ℕ) : τ (q + 1) (a + q + 1) = τ q (a + q + 1) - τ q (a + q) := by
    obtain ⟨i, j, h1, h2, h3⟩ := P_step (X := L) (rfl : a + q = _)
    simp only [τ]
    rw [h1, Preadditive.sub_comp, map_sub]
    congr 1
    have := moduleTrace_comp_comm (h (op ⦋a + q + 1⦌)) (h (op ⦋a + q⦌)) ((P q).f _ ≫ L.δ i ≫ f.app _) ((P q).f _ ≫ L.σ j)
    simp only [Category.assoc] at this ⊢
    rw [reassoc_of% h3, P_f_naturality_assoc, reassoc_of% h2] at this
    rwa [SimplicialObject.σ_naturality]
  have it (q : ℕ) : (fwdDiff 1)^[q] (τ 0) = fun a => τ q (a + q) := by
    induction' q with q ih
    · rfl
    · ext a; rw [Function.iterate_succ_apply', ih, fwdDiff, ← add_assoc, step, add_right_comm]
  have := shift_eq_sum_fwdDiff_iter 1 (τ 0) m 0
  simp only [it, zero_add, smul_eq_mul, mul_one, nsmul_eq_mul] at this
  exact this

def big (j : ℕ) : SimplexCategoryᵒᵖ := op ⦋j.factorial - 1⦌

lemma choose_big {q : ℕ} (hq : 0 < q) (h : (q : Λ) = 0) (k : ℕ) : ∀ᶠ j : ℕ in atTop, ((j.factorial - 1).choose k : Λ) = (-1) ^ k := by
  induction' k with k ih
  · simp
  filter_upwards [ih, eventually_ge_atTop (q * (k + 1))] with j ih hj
  obtain ⟨c, hc⟩ : q ∣ (j.factorial - 1 + 1).choose (k + 1) := Nat.dvd_of_mul_dvd_mul_right k.succ_pos <| by
    rw [← Nat.add_one_mul_choose_eq, Nat.sub_add_cancel j.factorial_pos]
    exact (Nat.dvd_factorial (by positivity) hj).mul_right _
  have := congrArg (Nat.cast (R := Λ)) hc
  rw [Nat.choose_succ_succ', Nat.cast_add, Nat.cast_mul, h, ih] at this
  linear_combination this

theorem Bdd.eventually_trace_app_eq_supertrace (hL : Bdd L) {q : ℕ} (hq : 0 < q) (h : (q : Λ) = 0) (f : L ⟶ L) : ∀ᶠ j in atTop, trc (f.app (big j)) = str f := by
  obtain ⟨hf, d, hd⟩ := hL
  have z (i) (hi : d ≤ i) : (PInfty ≫ AlternatingFaceComplex.map f).f i = 0 := by rw [HomologicalComplex.comp_f, hd i hi, zero_comp]
  filter_upwards [(eventually_all_finset (.range d)).2 fun k _ => choose_big hq h k, eventually_ge_atTop d] with j hj hdj
  rw [str, alternatingTrace_eq _ (d := j.factorial - 1 + 1) fun i hi => z i (by have := j.self_le_factorial; omega)]
  refine (trace_app_eq_sum_choose hf f _).trans (Finset.sum_congr rfl fun k _ => ?_)
  rcases le_or_gt d k with hk | hk
  · rw [z k hk, map_zero, mul_zero, mul_zero]
  · rw [hj k (Finset.mem_range.2 hk)]

theorem Bdd.str_eq (hL : Bdd L) {f : L ⟶ L} {g} (T : Homotopy (AlternatingFaceComplex.map f) g) : str f = alternatingTrace (PInfty ≫ g) :=
  alternatingTrace_htpy (fun _ => hL.1 _) _ hL.2.choose_spec T

theorem exists_perf {S : ChainComplex (ModuleCat.{0} Λ) ℕ} (hS : FiniteFree S) : ∃ (L : SimplicialModule₂ Λ) (i : S ⟶ AlternatingFaceComplex.obj L) (j : AlternatingFaceComplex.obj L ⟶ S),
    Perf L ∧ i ≫ j = 𝟙 _ ∧ ∀ (f : L ⟶ L) (g : S ⟶ S), Homotopy (AlternatingFaceComplex.map f) (j ≫ g ≫ i) → str f = alternatingTrace g := by
  classical
  have hP : Perf (Γ₀.obj S) := by
    refine ⟨fun n => ?_, hS.bounded.imp fun d hd m Z _ _ f hf => ?_⟩
    · have : ∀ a, Module.Free Λ (Γ₀.Obj.summand S n a :) := fun _ => hS.free _
      have : ∀ a, Module.Finite Λ (Γ₀.Obj.summand S n a :) := fun _ => hS.finite _
      have e := (ModuleCat.coprodIsoDirectSum (Γ₀.Obj.summand S n)).toLinearEquiv.symm
      exact ⟨Module.Free.of_equiv e, Module.Finite.equiv e⟩
    · refine congrArg ModuleCat.Hom.hom ((Γ₀.splitting S).hom_ext' (ModuleCat.ofHom f) 0 fun a => ?_)
      rcases le_total a.1.unop.len d with h | h
      · exact ModuleCat.hom_ext (LinearMap.ext fun x => hf _ a.e _ h)
      · exact (@ModuleCat.isZero_of_subsingleton _ _ _ (hd _ h)).eq_of_src _ _
  obtain ⟨i, j, h1, h2⟩ : ∃ (i : S ⟶ AlternatingFaceComplex.obj (Γ₀.obj S)) (j : _ ⟶ S), i ≫ j = 𝟙 _ ∧ j ≫ i = PInfty :=
    ⟨(Γ₀NondegComplexIso S).inv ≫ (Γ₀.splitting S).fromNondegComplex, (Γ₀.splitting S).toNondegComplex ≫ (Γ₀NondegComplexIso S).hom,
      by simp, by simp⟩
  refine ⟨_, i, j, hP, h1, fun f g T => ?_⟩
  rw [hP.bdd.str_eq T, ← h2, Category.assoc, reassoc_of% h1, alternatingTrace_comm (fun _ => hP.ff _) fun i => ⟨hS.free i, hS.finite i⟩,
    Category.assoc, h1, Category.comp_id]

def Dom {C : SimplicialModule₂ Λ} (F : C ⟶ C) (c : Λ) : Prop :=
  ∃ (L : SimplicialModule₂ Λ) (u : C ⟶ L) (v : L ⟶ C), Perf L ∧ Nonempty (SimplicialObjectHomotopy (u ≫ v) (𝟙 _)) ∧ str (v ≫ F ≫ u) = c

theorem Dom.of_complex {C : SimplicialModule₂ Λ} (F : C ⟶ C) {S : ChainComplex (ModuleCat.{0} Λ) ℕ} (hS : FiniteFree S) (e : HomotopyEquiv (AlternatingFaceComplex.obj C) S)
    (g : S ⟶ S) (T : Homotopy (AlternatingFaceComplex.map F ≫ e.hom) (e.hom ≫ g)) : Dom F (alternatingTrace g) := by
  obtain ⟨L, i, j, hL, h1, h2⟩ := exists_perf hS
  obtain ⟨u, ⟨hu⟩⟩ := doldKan_full_up_to_homotopy (e.hom ≫ i)
  obtain ⟨v, ⟨hv⟩⟩ := doldKan_full_up_to_homotopy (j ≫ e.inv)
  refine ⟨L, u, v, hL, doldKan_homotopy ?_, h2 _ _ ?_⟩
  · exact (hu.comp hv).trans ((Homotopy.ofEq (by simp [reassoc_of% h1])).trans e.homotopyHomInvId)
  · exact (hv.comp (hu.compLeft (AlternatingFaceComplex.map F))).trans
      ((((T.compLeft e.inv).trans (e.homotopyInvHomId.compRightId g)).compRight i).compLeft j)

end ArtinAllFields.GammaSpaceModel.Dual
