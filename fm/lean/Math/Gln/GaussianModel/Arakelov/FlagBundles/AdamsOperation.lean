import Gln.GaussianModel.Ramanujan.Cycles.BundleProducts
import Gln.GaussianModel.Ramanujan.Variety.Smooth.RegularAlong
import Gln.GaussianModel.Ramanujan.Variety.Smooth.VectorBundle
import Gln.GaussianModel.Ramanujan.Variety.GradedModule.InverseImage
import Gln.GaussianModel.Cohomology.Variety.Smooth

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace Arakelov.Flag
open RamanujanBound RamanujanBound.Variety CategoryTheory Function TensorProduct
variable {k : Type} {B : Type*} [Field k] [CharZero k] [AddCommGroup B] {X : Variety k} [X.Projective] {S : Set X.Point} {l : X.Mod → B} {n : ℕ} {U V W : X.Mod}

variable (S n l) in
structure Adds : Prop where
  null {V : X.Mod} [Module.Finite X.A V] : Disjoint S (X.supp V) → l V = 0
  exact {U V W : X.Mod} [Module.Finite X.A V] (f : U ⟶ V) (g : V ⟶ W) : Injective f → Exact f g → Surjective g → X.ProjDimLE S U n → X.ProjDimLE S W n → l V = l U + l W

theorem exists_cover (V : X.Mod) : ∃ (F : X.Mod) (p : F ⟶ V), Module.Finite X.A F ∧ Module.Projective X.A F ∧ (Module.Finite X.A V → Surjective p) := by
  by_cases h : Module.Finite X.A V
  · obtain ⟨_, _, p, s⟩ := V.exists_finite_free; exact ⟨_, p, inferInstance, inferInstance, fun _ => s⟩
  exact ⟨X.O, 0, inferInstance, inferInstanceAs (Module.Projective X.A X.A), h.elim⟩

theorem Adds.succ (h : Adds S l n) : ∃ L, Adds S L (n + 1) ∧ ∀ (V : X.Mod) [Module.Finite X.A V], X.ProjDimLE S V n → L V = l V := by
  choose F p _ _ onto using exists_cover (X := X)
  have ker {P V : X.Mod} [Module.Projective X.A P] {p : P ⟶ V} (s : Surjective p) (d : X.ProjDimLE S V (n + 1)) : X.ProjDimLE S (Mod.ker p) n := (ProjDimLE.succ_iff s).1 d
  have shoe {U V W P Q : X.Mod} [Module.Finite X.A P] [Module.Finite X.A Q] [Module.Projective X.A P] [Module.Projective X.A Q] (f : U ⟶ V) (g : V ⟶ W) (p : P ⟶ U) (q : Q ⟶ V)
      (i : Injective f) (e : Exact f g) (s : Surjective p) (t : Surjective (q ≫ g)) (a : X.ProjDimLE S U (n + 1)) (b : X.ProjDimLE S W (n + 1)) :
      l (Mod.ker (Mod.copair (p ≫ f) q)) = l (Mod.ker p) + l (Mod.ker (q ≫ g)) := by
    refine h.exact (Mod.lift (Mod.incl .. ≫ Mod.inl ..) _ (by simp +contextual)) (Mod.lift (Mod.incl .. ≫ Mod.snd ..) _ fun m => by
      simpa [e.apply_apply_eq_zero] using congrArg g (show f (p m.1.1) + q m.1.2 = 0 from m.2)) (fun _ _ e => Subtype.ext congr($e.1.1)) ?_ (fun m => ?_) (ker s a) (ker t b)
    · rintro ⟨⟨x, y⟩, m⟩
      refine ⟨fun e => ?_, fun ⟨_, e⟩ => e ▸ rfl⟩
      obtain rfl : y = 0 := congr($e.1)
      exact ⟨⟨x, i (by simpa using m)⟩, rfl⟩
    obtain ⟨x, k⟩ := s.exists.1 ((e _).1 m.2)
    exact ⟨⟨(-x, m), by simp [k]⟩, rfl⟩
  have any {P V : X.Mod} [Module.Finite X.A P] [Module.Projective X.A P] (q : P ⟶ V) (s : Surjective q) (d : X.ProjDimLE S V (n + 1)) :
      l (F V) - l (Mod.ker (p V)) = l P - l (Mod.ker q) := by
    have half {P Q : X.Mod} [Module.Finite X.A P] [Module.Finite X.A Q] [Module.Projective X.A P] [Module.Projective X.A Q] {p : P ⟶ V} (q : Q ⟶ V) (s : Surjective p) {K : X.Mod}
        [Module.Finite X.A K] (f : Mod.ker p ⟶ K) (g : K ⟶ Q) (i e t) := h.exact f g i e t (ker s d) projDimLE_of_projective
    have t := onto V (.of_surjective q.hom s)
    rw [sub_eq_sub_iff_add_eq_add, add_comm, add_comm (l P)]
    refine (half (p V) s (K := Mod.ker (Mod.copair q (p V))) (Mod.lift (Mod.incl .. ≫ Mod.inl ..) _ (by simp)) (Mod.incl .. ≫ Mod.snd ..) (fun _ _ e => Subtype.ext congr($e.1.1)) ?_
      fun y => ⟨⟨(-surjInv s (p V y), y), by simp [surjInv_eq]⟩, rfl⟩).symm.trans (half q t (Mod.lift (Mod.incl .. ≫ Mod.inr ..) _ (by simp)) (Mod.incl .. ≫ Mod.fst ..)
      (fun _ _ e => Subtype.ext congr($e.1.2)) ?_ fun x => ⟨⟨(x, -surjInv t (q x)), by simp [surjInv_eq]⟩, rfl⟩) <;>
        refine fun ⟨(x, y), m⟩ => ⟨?_, fun ⟨_, e⟩ => e ▸ rfl⟩ <;> intro e <;> dsimp at e <;> subst e <;> exact ⟨⟨_, by simpa using m⟩, rfl⟩
  have same (V : X.Mod) [Module.Finite X.A V] (d : X.ProjDimLE S V n) : l (F V) - l (Mod.ker (p V)) = l V := sub_eq_of_eq_add'
    (h.exact (Mod.incl ..) (p V) Subtype.val_injective (p V).hom.exact_subtype_ker_map (onto V ‹_›) (ker (onto V ‹_›) (d.mono le_rfl n.le_succ)) d)
  refine ⟨_, ⟨fun z => (same _ ((projDimLE_zero_iff.2 (flatOn_of_disjoint z)).mono le_rfl n.zero_le)).trans (h.null z), fun {U V W} _ f g i e s a b => ?_⟩, same⟩
  have t := s.comp (onto V ‹_›)
  rw [any (Mod.copair (p U ≫ f) (p V)) (fun v => ⟨(0, surjInv (onto V ‹_›) v), by simp [surjInv_eq]⟩) (.extension (.of_injective i) (.of_exact e) (.of_surjective s) a b),
    any (p V ≫ g) t b, shoe f g _ _ i e (onto U (.of_injective f.hom i)) t a b, h.exact (Mod.inl (F U) (F V)) (Mod.snd ..) (Prod.mk_left_injective _)
      (Exact.inl_snd (R := X.A)) Prod.snd_surjective projDimLE_of_projective projDimLE_of_projective]
  abel

variable (V) in
def sym : V.tensor V ⟶ V.tensor V := 𝟙 _ + (V.tensorComm V).hom

variable (V l) in
def square : B := 2 • l (Mod.image (sym V)) - l (V.tensor V)

theorem on_univ (V : X.Mod) [Module.Finite X.A V] : V.IsCoherentSupportedIn .univ := ⟨.of_finite, le_top⟩

section
variable (h : IsAdditive .univ l) (z : ∀ (V : X.Mod) [Module.Finite X.A V], Disjoint S (X.supp V) → l V = 0) [Module.Finite X.A U] [Module.Finite X.A V] [Module.Finite X.A W]
include h

theorem ker_add_image (f : U ⟶ V) : l U = l (Mod.ker f) + l (Mod.image f) :=
  h.exact (Mod.incl ..) (Mod.lift f _ f.hom.mem_range_self) (on_univ _) Subtype.val_injective (fun _ => by simp [Subtype.ext_iff]) f.hom.surjective_rangeRestrict

include z

theorem eq_of_isoOn (f : U ⟶ V) (i : X.InjOn S f.hom) (s : X.SurjOn S f.hom) : l U = l V := by
  rw [ker_add_image h f, h.exact (V.incl f.hom.range) (Mod.toQuot ..) (on_univ _) Subtype.val_injective (LinearMap.exact_subtype_mkQ _) (Submodule.mkQ_surjective _),
    z (Mod.ker f) (injOn_iff_disjoint.1 i), z (Mod.coker f) (surjOn_iff_disjoint.1 s), add_comm]

theorem image_add_image (f : U ⟶ V) (g : V ⟶ W) (e : ∀ u, g (f u) = 0) (k : ∀ x ∈ S, ∀ v, g v = 0 → ∃ a ∉ x.ideal, ∃ u, f u = a • v) : l V = l (Mod.image f) + l (Mod.image g) := by
  rw [ker_add_image h g, eq_of_isoOn h z (Mod.lift (V.incl f.hom.range) g.hom.ker (by simpa)) (.of_injective fun _ _ e => Subtype.ext congr($e.1))
    (surjOn_iff.2 fun x m v => by simpa [Subtype.ext_iff] using k x m v v.2)]

theorem image_eq {P Q : X.Mod} [Module.Finite X.A P] {f : U ⟶ V} {g : P ⟶ Q} (p : U ⟶ P) (i : Q ⟶ V) (s : Surjective p) (inj : X.InjOn S i.hom) (e : ∀ u, i (g (p u)) = f u) :
    l (Mod.image g) = l (Mod.image f) :=
  eq_of_isoOn h z (Mod.lift (Mod.incl .. ≫ i) _ (by simp [s.forall, e])) (.of_comp (g := Submodule.subtype _) (inj.comp (.of_injective Subtype.val_injective)))
    (.of_surjective fun ⟨_, u, k⟩ => ⟨⟨_, p u, rfl⟩, Subtype.ext ((e u).trans k)⟩)

omit [Module.Finite X.A U] [Module.Finite X.A V] [Module.Finite X.A W] in
theorem adds_square : Adds S (square l) 0 where
  null {V} _ d := by
    have := d.mono_right ((supp_tensor_subset (M := V) (N := V)).trans Set.inter_subset_left)
    rw [square, z (V.tensor V) this, z _ (Set.disjoint_left.2 fun _ m k => this.notMem_of_mem_left m ((InjOn.of_injective (Submodule.subtype_injective _)).supp ⟨m, k⟩))]; simp
  exact {U V W} _ f g i e s a b := by
    have := Module.Finite.of_injective f.hom i; have := Module.Finite.of_surjective g.hom s
    rw [projDimLE_zero_iff] at a b
    have c := a.extension b (.of_injective i) (.of_exact e) (.of_surjective s)
    let ff := Mod.tensorMap f f; let gg := Mod.tensorMap g g; let f₁ := Mod.tensorMap f (𝟙 V); let f₂ := Mod.tensorMap (𝟙 U) f
    let alt := 𝟙 _ - (U.tensorComm U).hom
    have two {M : X.Mod} (x : M) : (2⁻¹ : k) • (x + x) = x := by module
    have swap {M : X.Mod} (x) : (M.tensorComm M).hom ((M.tensorComm M).hom x) = x := TensorProduct.comm_comm ..
    have nat {M N : X.Mod} (f : M ⟶ N) (x) : Mod.tensorMap f f (sym M x) = sym N (Mod.tensorMap f f x) := (map_add ..).trans (congrArg _ (map_comm ..))
    have inj {M : X.Mod} (d : X.FlatOn S M) := And.intro (d.injOn_lTensor (.of_injective (f := f.hom) i)) (d.injOn_rTensor (.of_injective (f := f.hom) i))
    have short {U V W : X.Mod} [Module.Finite X.A U] [Module.Finite X.A V] (f : U ⟶ V) (g : V ⟶ W) (i : X.InjOn S f.hom) (e : Exact f g) (s : Surjective g) : l V = l U + l W := by
      rw [h.exact (V.incl f.hom.range) g (on_univ _) Subtype.val_injective (fun _ => by simp [e _]) s, ker_add_image h f, z (Mod.ker f) (injOn_iff_disjoint.1 i), zero_add]
    have left (M : X.Mod) [Module.Finite X.A M] (d) := short (Mod.tensorMap (𝟙 M) f) (Mod.tensorMap (𝟙 _) g) (inj d).1 (lTensor_exact M e s) (g.hom.lTensor_surjective M s)
    have A := image_add_image h z alt (sym U) (by simp [alt, sym, swap]) fun x _ v (e : v + _ = 0) =>
      ⟨1, x.ideal.one_notMem, (2⁻¹ : k) • v, by simp [alt, eq_neg_of_add_eq_zero_right e, ← smul_add, two]⟩
    have B := image_add_image h z (alt ≫ f₂) (f₁ ≫ sym V) (fun u => u.inductionOn (fun _ _ => by simp [alt, f₁, f₂, sym, Mod.tensorComm]) (by simp +contextual only [map_add, add_zero, implies_true]))
      fun x m v (zero : sym V (f₁ v) = 0) => by
        obtain ⟨r, n, q⟩ := injOn_iff.1 (inj b).2 x m (g.hom.lTensor U v) (.trans (v.inductionOn (motive := fun v => f.hom.rTensor W (g.hom.lTensor U v) = g.hom.lTensor V (sym V (f₁ v)))
          (fun _ _ => by simp [f₁, sym, Mod.tensorComm, e.apply_apply_eq_zero])
          (by simp +contextual only [map_add, implies_true])) ((congrArg (g.hom.lTensor V) zero).trans (map_zero _)))
        obtain ⟨y, q⟩ := (lTensor_exact U e s (r • v)).1 (by rwa [map_smul])
        obtain ⟨t, n', q'⟩ := injOn_iff.1 ((inj c).2.comp (inj a).1) x m (sym U y) (by
          rw [LinearMap.rTensor_comp_lTensor]; exact (nat f y).trans (by rw [← smul_zero r, ← zero, ← map_smul, ← map_smul, ← q]; simp [f₁]))
        refine ⟨t * r, x.isPrime.mul_notMem n' n, (2⁻¹ : k) • t • y, ?_⟩
        rw [← map_smul] at q'
        rw [mul_smul, ← q, ← map_smul]; generalize t • y = y at q'
        exact congrArg f₂ (by simp [alt, eq_neg_of_add_eq_zero_right q']; module)
    have C := h.exact (U := Mod.image (f₁ ≫ sym V)) (V := Mod.image (sym V)) (W := Mod.image (sym W)) (Mod.lift (Mod.incl ..) _ (by simp)) (Mod.lift (Mod.incl .. ≫ gg) _ (by
      rintro ⟨_, x, rfl⟩; exact ⟨_, (nat g x).symm⟩)) (on_univ _) (fun _ _ e => Subtype.ext congr($e.1)) ?_ ?_
    · rw [← image_eq h z (f := alt ≫ f₂) (g := alt) (𝟙 _) f₂ surjective_id (inj a).1 fun _ => rfl, left U a] at B
      simp only [square, short f₁ (Mod.tensorMap g (𝟙 _)) (inj c).2 (rTensor_exact V e s) (g.hom.rTensor_surjective V s), left U a, left W b,
        eq_of_isoOn h z (W.tensorComm U).hom (.of_injective (TensorProduct.comm ..).injective) (.of_surjective (TensorProduct.comm ..).surjective)]
      linear_combination (norm := module) 2 • (C - B + A)
    · rintro ⟨_, x, rfl⟩
      refine ⟨fun q => ?_, by rintro ⟨⟨_, y, rfl⟩, q⟩; exact q ▸ Subtype.ext ((nat g _).trans (by simp [f₁, map_map, e.linearMap_comp_eq_zero]))⟩
      obtain ⟨_, ⟨u, rfl⟩, _, ⟨v, rfl⟩, q⟩ := Submodule.mem_sup.1 ((map_ker e s e s).le congr($q.1))
      refine ⟨⟨_, (2⁻¹ : k) • ((V.tensorComm U).hom u + v), rfl⟩, Subtype.ext (.trans (((f₁ ≫ sym V).hom.map_smul_of_tower ..).trans (congrArg _ ?_)) (two (sym V x)))⟩
      refine .trans (b := sym V (f.hom.lTensor V u + f₁ v)) ?_ ((congrArg _ q).trans (by simp [sym, swap, add_comm]))
      simp [sym, show f₁ ((V.tensorComm U).hom u) = (V.tensorComm V).hom (f.hom.lTensor V u) from map_comm .., swap]; abel
    rintro ⟨_, x, rfl⟩
    obtain ⟨x, rfl⟩ := TensorProduct.map_surjective s s x
    exact ⟨⟨_, x, rfl⟩, Subtype.ext (nat g x)⟩
end

variable [X.IsSmooth]

theorem projDimLE (V : X.Mod) : X.ProjDimLE S V X.dim := (‹X.IsSmooth›.1.regular.projDimLE V).mono (by simp) le_rfl

theorem Adds.exists_additive (h : Adds S l 0) : ∃ L, IsAdditive .univ L ∧ ∀ (V : X.Mod) [Module.Finite X.A V], X.FlatOn S V → L V = l V := by
  obtain ⟨M, k, e⟩ : ∃ L, Adds S L X.dim ∧ ∀ (V : X.Mod) [Module.Finite X.A V], X.FlatOn S V → L V = l V := X.dim.rec ⟨l, h, by simp⟩ fun n ⟨_, h, e⟩ =>
    h.succ.imp fun _ => And.imp_right fun k V _ f => (k V ((projDimLE_zero_iff.2 f).mono le_rfl n.zero_le)).trans (e V f)
  obtain ⟨L, a, q⟩ := IsFamily.exists_additive (S := .univ) (l := fun _ => M) ⟨fun _ o n => have := o.1; k.null (by simp [n.supp_eq]),
    fun f g _ o i e s => have := o.1; k.exact f g i e s (projDimLE _) (projDimLE _), by simp⟩
  refine ⟨L, a, fun V i f => .trans ((on_univ V).induction (P := fun V => Module.Finite X.A V → L V = M V) (fun _ n _ => (a.null n).trans (k.null (by simp [n.supp_eq])).symm)
    (fun x _ g _ => q x trivial _ ⟨x.over.1, x.over.2⟩) (fun U V W o ⟨f, g, i, e, s⟩ p q _ => ?_) i) (e V f)⟩
  rw [a.exact f g o i e s, k.exact f g i e s (projDimLE _) (projDimLE _), p (.of_injective f.hom i), q (.of_surjective g.hom s)]

theorem ext_bundle {L : X.Mod → B} (h : IsAdditive .univ l) (a : IsAdditive .univ L) (e : ∀ V : X.Mod, X.Bundle V → l V = L V) (V : X.Mod) [Module.Finite X.A V] : l V = L V := by
  have d := projDimLE (S := .univ) V
  generalize X.dim = n at d
  induction n generalizing V with
  | zero => exact e V ⟨‹_›, projDimLE_zero_iff.1 d⟩
  | succ n ih =>
    obtain ⟨F, p, _, _, s⟩ := exists_cover V
    have q {l : _ → B} (h : IsAdditive .univ l) := h.exact (Mod.incl ..) p (on_univ _) Subtype.val_injective p.hom.exact_subtype_ker_map (s ‹_›)
    simpa [q h, q a, ih (Mod.ker p) ((ProjDimLE.succ_iff (s ‹_›)).1 d)] using e F bundle_of_flat

variable (l) in
def adams : X.Mod → B := Classical.epsilon fun L => IsAdditive .univ L ∧ ∀ V : X.Mod, X.Bundle V → L V = square l V

theorem adams_spec (h : IsAdditive .univ l) : IsAdditive .univ (adams l) ∧ ∀ V : X.Mod, X.Bundle V → adams l V = square l V :=
  Classical.epsilon_spec ((adds_square (S := .univ) h fun V _ d => h.null (V.null_iff.2 (by simpa using d))).exists_additive.imp fun _ =>
    And.imp_right fun e (V : X.Mod) (b : X.Bundle V) => @e V b.1 b.2)

theorem adams_eq_zero (h : IsAdditive .univ l) (z : ∀ (V : X.Mod) [Module.Finite X.A V], Disjoint S (X.supp V) → l V = 0) (V : X.Mod) [Module.Finite X.A V]
    (d : Disjoint S (X.supp V)) : adams l V = 0 := have ⟨_, a, e⟩ := (adds_square h z).exists_additive
  (ext_bundle (adams_spec h).1 a (fun V b => ((adams_spec h).2 V b).trans (@e V b.1 (b.2.mono le_top)).symm) V).trans ((e V (flatOn_of_disjoint d)).trans ((adds_square h z).null d))

theorem isAdditive_adams (h : IsAdditive .univ l) (m) : IsAdditive .univ (adams^[m] l) := Function.Iterate.rec _ h (fun _ h => (adams_spec h).1) m

variable (V) in
structure IsLine : Prop where
  bundle : X.Bundle V
  cyclic (x : X.Point) : ∃ a ∉ x.ideal, ∃ e : V, ∀ v, ∃ c : X.A, c • e = a • v

omit [X.IsSmooth] in
theorem IsLine.tensor (h : IsLine V) : IsLine (V.tensor V) := ⟨h.1.tensor h.1, fun x => have ⟨a, n, e, k⟩ := h.2 x
  ⟨_, x.isPrime.mul_notMem n n, e ⊗ₜ e, fun z => z.inductionOn (fun u v => have ⟨c, p⟩ := k u; have ⟨d, q⟩ := k v; ⟨c * d, by simp only [← smul_tmul_smul, p, q]⟩)
    fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by rw [add_smul, smul_add, p, q]⟩⟩⟩

theorem IsLine.adams (h : IsLine V) (a : IsAdditive .univ l) : adams l V = l (V.tensor V) := by
  have := h.1.1
  rw [(adams_spec a).2 V h.1, square, a.of_isoOn_supp (on_univ _) (on_univ _) (Mod.incl _ (sym V).hom.range) (.mk (.of_injective Subtype.val_injective) (surjOn_iff.2 fun x _ z => ?_)),
    two_smul, add_sub_cancel_right]
  obtain ⟨a, n, e, q⟩ := h.2 x
  refine ⟨_, x.isPrime.mul_notMem n n, z.inductionOn (fun u v => ?_) fun _ _ ⟨c, p⟩ ⟨d, q⟩ => ⟨c + d, by rw [map_add, smul_add, p, q]⟩⟩
  obtain ⟨c, p⟩ := q u; obtain ⟨d, q⟩ := q v
  refine ⟨(c * d) • (2⁻¹ : k) • ⟨_, e ⊗ₜ e, rfl⟩, ?_⟩
  rw [← smul_tmul_smul a, ← p, ← q, smul_tmul_smul, map_smul]
  exact congrArg _ (show (2⁻¹ : k) • (e ⊗ₜ[X.A] e + e ⊗ₜ e) = _ by module)

end Arakelov.Flag
