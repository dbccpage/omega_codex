import Gln.GaussianModel.ArthurParameters.Chow.SheafCycle

set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Chow
open RamanujanBound Variety Set
open Function (Injective Surjective Bijective Exact)
open CategoryTheory RamanujanBound.Variety.Mod
variable {k : Type} [Field k] {X : Variety k} [X.Projective] {S T : Set X.Point} {x y : X.Point} {U V W : X.Mod} {d : ℕ} {B : Type*} [AddCommGroup B]

inductive Filtered (R : X.Mod → B → Prop) : X.Mod → B → Prop
  | base {V b} : R V b → Filtered R V b
  | ext {U V W a b} : IsExt U V W → Filtered R U a → Filtered R W b → Filtered R V (a + b)

theorem exists_additive (R : X.Mod → B → Prop) (null : ∀ V : X.Mod, X.Null V → R V 0)
    (split : ∀ {U V W b}, R V b → IsExt U V W → ∃ a c, R U a ∧ R W c ∧ b = a + c) (unique : ∀ {V a b}, R V a → R V b → a = b)
    (gen : ∀ x ∈ S, ∀ g, ∃ b, R (x.sheaf.twist g) b) : ∃ L, IsAdditive S L ∧ ∀ V b, R V b → L V = b := by
  have cut {U V W b} (v : Filtered R V b) (e : IsExt U V W) : ∃ a c, Filtered R U a ∧ Filtered R W c ∧ b = a + c := by
    induction v generalizing U W with
    | base r => obtain ⟨a, c, p, q, e⟩ := split r e; exact ⟨a, c, .base p, .base q, e⟩
    | ext e' _ _ p q =>
      obtain ⟨A, B, C, D, a, b, c, d⟩ := e.refine e'
      obtain ⟨⟨_, _, p₁, p', rfl⟩, _, _, q₁, q', rfl⟩ := And.intro (p c) (q d)
      exact ⟨_, _, .ext a p₁ q₁, .ext b p' q', by abel⟩
  have one {V a b} (v : Filtered R V a) (r : R V b) : a = b := by
    induction v generalizing b with
    | base s => exact unique s r
    | ext e _ _ p q => obtain ⟨_, _, a, c, rfl⟩ := split r e; rw [p a, q c]
  have two {V a b} (v : Filtered R V a) (r : Filtered R V b) : b = a := by
    induction v generalizing b with
    | base s => exact one r s
    | ext e _ _ p q => obtain ⟨_, _, a, c, rfl⟩ := cut r e; rw [p a, q c]
  have val {V b} (v : Filtered R V b) : Classical.epsilon (Filtered R V) = b := two v (Classical.epsilon_spec ⟨b, v⟩)
  have ex {V : X.Mod} (o : V.IsCoherentSupportedIn S) : ∃ b, Filtered R V b := o.induction (P := fun V => ∃ b, Filtered R V b) (fun N n => ⟨0, .base (null N n)⟩)
    (fun x m g => (gen x (o.2 m) g).imp fun _ => .base) fun _ _ _ _ e ⟨_, p⟩ ⟨_, q⟩ => ⟨_, .ext e p q⟩
  exact ⟨fun V => Classical.epsilon (Filtered R V), .of_ext (fun V n => val (.base (null V n))) fun U V W o e =>
    val (.ext e (Classical.epsilon_spec (ex (o.left e))) (Classical.epsilon_spec (ex (o.right e)))), fun V b r => val (.base r)⟩

theorem exists_generator {g} (i : V ⟶ x.sheaf.twist g) (inj : Injective i.hom) {h} {v : V} (m : v ∈ V.deg h) (ne : v ≠ 0) :
    ∃ s : X.Form, s.val ∉ x.ideal ∧ s.deg = h + g ∧ i v = Submodule.mkQ _ s.val := by
  obtain ⟨a, p, e⟩ := i.map_mem m
  exact ⟨⟨_, a, p⟩, fun m => ne (inj (e.symm.trans (((Submodule.Quotient.mk_eq_zero _).2 m).trans (map_zero _).symm))), rfl, e.symm⟩

theorem exists_ne_zero (m : x ∈ X.supp V) : ∃ h, ∃ v ∈ V.deg h, v ≠ 0 := by
  by_contra! no
  exact V.notMem_supp_of_deg (fun g v h => ⟨1, x.ideal.one_notMem, by simp [no g v h]⟩) m

theorem smul_mk_comm (a b : X.A) : a • Submodule.mkQ x.ideal b = b • Submodule.mkQ x.ideal a := by simp only [← map_smul, smul_eq_mul, mul_comm]

theorem coker_on_of_mem {g} (i : V ⟶ x.sheaf.twist g) (inj : Injective i.hom) (m : x ∈ X.supp V) : (coker i).IsCoherentSupportedIn (Ioi x) := by
  obtain ⟨h, v, p, ne⟩ := exists_ne_zero m
  obtain ⟨s, n, -, e⟩ := exists_generator i inj p ne
  have o := (x.over.on.twist g).quot i.hom.range
  refine ⟨o.1, fun y m => lt_of_le_of_ne (a := x) (b := y) (o.2 m) ?_⟩
  rintro rfl
  refine Variety.notMem_supp.2 ?_ m
  rintro ⟨⟨a⟩⟩
  exact ⟨s.val, n, (Submodule.Quotient.mk_eq_zero _).2 ⟨(show X.A from a) • v, by rw [map_smul, e]; exact smul_mk_comm ..⟩⟩

theorem exists_class (T : Set X.Point) (d : ℕ) (le : S ⊆ upTo (d + 1)) (top : ∀ x ∈ S, x.dim = d + 1 → x ∈ T) :
    ∃ L : X.Mod → Cycle X ⧸ rat T, IsAdditive S L ∧ ∀ V : X.Mod, V.IsCoherentSupportedIn (upTo d) → L V = (rat T).mkQ (cycle X d V) := by
  refine (exists_additive (fun V b => V.IsCoherentSupportedIn (upTo d) ∧ b = (rat T).mkQ (cycle X d V) ∨ ∃ x ∈ T, x.dim = d + 1 ∧ x ∈ X.supp V ∧
    ∃ r : X.Form, r.val ∉ x.ideal ∧ ∃ i : V ⟶ x.sheaf.twist r.deg, Injective i.hom ∧ b = (rat T).mkQ (div x r - cycle X d (coker i)))
    (fun V n => .inl ⟨.of_null n, by simp [cycle_eq_zero (.of_null n)]⟩) ?_ ?_ fun x m g => ?_).imp fun L h => ⟨h.1, fun V o => h.2 _ _ (.inl ⟨o, rfl⟩)⟩
  · rintro U V W _ (⟨o, rfl⟩ | ⟨x, t, dim, m, r, n, i, inj, rfl⟩) e
    · exact ⟨_, _, .inl ⟨o.left e, rfl⟩, .inl ⟨o.right e, rfl⟩, ((isAdditive_cycle d).map (rat T).mkQ).ext o e⟩
    obtain ⟨f, g, a, e, s⟩ := e
    by_cases u : x ∈ X.supp U
    · have o := (coker_on_of_mem (f ≫ i) (inj.comp a) u).mono (Ioi_subset dim.le)
      have ex := isExt_comp f i inj
      let j : coker f ⟶ W := ⟨(Function.Exact.linearEquivOfSurjective (f := f.hom) (g := g.hom) e s).1, by rintro _ _ ⟨v, h, rfl⟩; exact g.map_mem h⟩
      have bij : Bijective j.hom := LinearEquiv.bijective _
      refine ⟨_, _, .inr ⟨x, t, dim, u, r, n, f ≫ i, inj.comp a, rfl⟩, .inl ⟨(o.left ex).of_surjective j bij.2, rfl⟩, ?_⟩
      rw [← map_add, (isAdditive_cycle d).ext o ex, (isAdditive_cycle d).of_bijective (o.left ex) j bij]
      congr 1; abel
    have zero (v : U) : v = 0 := by
      obtain ⟨c, n, e⟩ := Variety.notMem_supp.1 u v
      refine a (inj (smul_injective n ?_))
      change c • i (f v) = c • i (f 0)
      simp only [← map_smul, e, smul_zero]
    have nul : X.Null U := fun v => zero v ▸ zero_mem _
    have ginj : Injective g.hom := (injective_iff_map_eq_zero _).2 fun v h => by obtain ⟨v, rfl⟩ := (e v).1 h; simp [zero v]
    let j := (isoOfBijective g ⟨ginj, s⟩).inv
    have bij : Bijective j.hom := Function.bijective_iff_has_inverse.2 ⟨(isoOfBijective g ⟨ginj, s⟩).hom.hom,
      fun v => congr($((isoOfBijective g ⟨ginj, s⟩).inv_hom_id).hom v), fun v => congr($((isoOfBijective g ⟨ginj, s⟩).hom_inv_id).hom v)⟩
    refine ⟨_, _, .inl ⟨.of_null nul, rfl⟩, .inr ⟨x, t, dim, supp_subset_of_injective _ ginj m, r, n, j ≫ i, inj.comp bij.1, rfl⟩, ?_⟩
    rw [cycle_eq_zero (.of_null nul), map_zero, zero_add]
    exact congrArg (fun P : Submodule X.A (X.A ⧸ x.ideal) => (rat T).mkQ (div x r - cycle X d (_ ⧸ P)))
      (LinearMap.range_comp_of_range_eq_top i.hom (LinearMap.range_eq_top.2 bij.2)).symm
  · rintro V _ _ (⟨o, rfl⟩ | ⟨x, t, dim, m, r, n, i, inj, rfl⟩) (⟨o', rfl⟩ | ⟨x', -, dim', m', r', n', i', inj', rfl⟩)
    · rfl
    · have : x'.dim ≤ d := o.2 m'; omega
    · have : x.dim ≤ d := o'.2 m; omega
    obtain rfl := Point.eq_of_dim_le (((x.over.on.twist _).of_injective i inj).2 m') (by omega)
    obtain ⟨h, v, p, ne⟩ := exists_ne_zero m
    obtain ⟨⟨s, a, b, e⟩, s', a', b', e'⟩ := And.intro (exists_generator i inj p ne) (exists_generator i' inj' p ne)
    have key {g} (i : V ⟶ x.sheaf.twist g) (inj : Injective i.hom) {s : X.Form} (a : s.val ∉ x.ideal) :
        cycle X d (_ ⧸ (LinearMap.lsmul X.A (X.A ⧸ x.ideal) s.val ∘ₗ i.hom).range) = cycle X d (coker i) + div x s :=
      div_eq_cycle dim s ▸ cycle_comp i ((x.sheaf.twist g).mul s) (smul_injective a) ((coker_on_of_mem i inj m).mono (Ioi_subset dim.le))
        ((coker_on_Ioi (x.over.on.twist g) a).mono (Ioi_subset dim.le))
    have : LinearMap.lsmul X.A (X.A ⧸ x.ideal) s'.val ∘ₗ i.hom = LinearMap.lsmul X.A (X.A ⧸ x.ideal) s.val ∘ₗ i'.hom := LinearMap.ext fun w => by
      obtain ⟨c, q⟩ := Submodule.mkQ_surjective x.ideal (i w)
      have : s.val • w = c • v := inj (by rw [map_smul, map_smul, e, ← q]; exact smul_mk_comm ..)
      change s'.val • i w = s.val • i' w
      rw [← map_smul i'.hom, this, map_smul, e', ← q]; exact smul_mk_comm ..
    have E := congrArg (rat T).mkQ ((key i inj a').symm.trans (this ▸ key i' inj' a))
    have F : (rat T).mkQ _ = (rat T).mkQ _ :=
      div_rat (s := r * s') (t := r' * s) t (x.isPrime.mul_notMem n a') (x.isPrime.mul_notMem n' a) (by simp only [Form.deg_mul, b, b']; abel)
    simp only [div_form_mul n a', div_form_mul n' a, map_add, map_sub] at E F ⊢
    linear_combination (norm := abel) F - E
  by_cases dim : x.dim = d + 1
  · obtain ⟨r, p, a, b, e⟩ := exists_forms_deg x g
    exact ⟨_, .inr ⟨x, top x m dim, dim, (supp_quot_ring (I := x.ideal)).ge (le_refl x.ideal), r, a,
      ⟨LinearMap.lsmul X.A _ p.val, fun h => x.sheaf.smul_mem' p.mem h (by rw [e]; abel)⟩, smul_injective b, rfl⟩⟩
  · exact ⟨_, .inl ⟨(sheaf_on isUpperSet_upTo (Nat.le_of_lt_succ (lt_of_le_of_ne (le m) dim))).twist g, rfl⟩⟩

end ArthurParameters.Chow
