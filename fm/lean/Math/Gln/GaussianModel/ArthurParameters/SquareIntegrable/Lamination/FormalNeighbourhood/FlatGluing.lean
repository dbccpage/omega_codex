import Gln.GaussianModel.ArthurParameters.SquareIntegrable.Lamination.FormalNeighbourhood.Denominators
import Gln.GaussianModel.Ramanujan.Laminations.Theta.Gluing

noncomputable section

namespace ArthurParameters.Near

open RamanujanBound Variety Covering CategoryTheory TensorProduct GrMod

variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {M : X.Mod} {J J' K : Ideal X.A}

variable (M) in
def restrict (l : J ≤ K) : X.H 0 ((X.A ⧸ J) ⊗[X.A] M) →ₗ[X.A] X.H 0 ((X.A ⧸ K) ⊗[X.A] M) := X.mapH 0 ((Submodule.factor l).rTensor M)

theorem mapH_rTensor {U V W : Type} [AddCommGroup U] [Module X.A U] [AddCommGroup V] [Module X.A V] [AddCommGroup W] [Module X.A W] (u : U →ₗ[X.A] V)
    (v : V →ₗ[X.A] W) (t) : X.mapH 0 (v.rTensor M) (X.mapH 0 (u.rTensor M) t) = X.mapH 0 ((v ∘ₗ u).rTensor M) t := by
  rw [mapH_mapH, LinearMap.rTensor_comp]

theorem restrict_restrict (l : J ≤ J') (l' : J' ≤ K) (t) : restrict M l' (restrict M l t) = restrict M (l.trans l') t := by
  simp only [restrict, mapH_rTensor, Submodule.factor_comp]

private theorem natural {U V U' V' : Type} [AddCommGroup U] [Module X.A U] [AddCommGroup V] [Module X.A V] [AddCommGroup U'] [Module X.A U'] [AddCommGroup V']
    [Module X.A V'] (a : X.H 0 U ≃ₗ[X.A] U') (b : X.H 0 V ≃ₗ[X.A] V') (f : U →ₗ[X.A] V) (g : U' →ₗ[X.A] V')
    (h : ∀ w, g (a (X.toH _ w)) = b (X.toH _ (f w))) (t) : b.symm (g (a t)) = X.mapH 0 f t :=
  LinearMap.congr_fun (H_ext (f := b.symm.toLinearMap ∘ₗ g ∘ₗ a.toLinearMap) (by simp [h])) t

variable (flat : X.FlatOn C.Z M)

include flat

theorem existsUnique_glue [X.Homog J] [X.Homog J'] [X.Homog K] (z : X.zeros K ⊆ C.Z) (l : K ≤ J) (l' : K ≤ J') (e : J ⊓ J' ≤ K) {a b}
    (h : restrict M (le_sup_left : J ≤ J ⊔ J') a = restrict M le_sup_right b) : ∃! t, restrict M l t = a ∧ restrict M l' t = b := by
  let f := (Submodule.factor l).prod (Submodule.factor l')
  let g := (Submodule.factor (le_sup_left : J ≤ J ⊔ J')).coprod (-Submodule.factor (le_sup_right : J' ≤ J ⊔ J'))
  have inj : Function.Injective f := (injective_iff_map_eq_zero _).2 <| (Submodule.mkQ_surjective _).forall.2 fun c z =>
    (Submodule.Quotient.mk_eq_zero _).2 (e ⟨(Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.fst z), (Submodule.Quotient.mk_eq_zero _).1 (congrArg Prod.snd z)⟩)
  have onto : Function.Surjective g := (Submodule.mkQ_surjective _).forall.2 fun c => ⟨(J.mkQ c, 0), by rw [LinearMap.coprod_apply, map_zero, add_zero]; rfl⟩
  have ex : Function.Exact f g := by
    rintro ⟨⟨a⟩, ⟨b⟩⟩
    refine ⟨fun z => ?_, fun ⟨c, e⟩ => by obtain ⟨c⟩ := c; exact e ▸ add_neg_cancel ((J ⊔ J').mkQ c)⟩
    obtain ⟨u, hu, v, hv, e⟩ := Submodule.mem_sup.1 ((Submodule.Quotient.eq (J ⊔ J') (x := a) (y := b)).1 (add_neg_eq_zero.1 z))
    exact ⟨K.mkQ (a - u), Prod.ext ((Submodule.Quotient.eq J (x := a - u) (y := a)).2 (by simpa))
      ((Submodule.Quotient.eq J' (x := a - u) (y := b)).2 (by convert hv; linear_combination -e))⟩
  let F : X.O.quot K ⟶ (X.O.quot J).prod (X.O.quot J') := ⟨f, by rintro _ _ ⟨m, h, rfl⟩; exact ⟨⟨m, h, rfl⟩, m, h, rfl⟩⟩
  let G : (X.O.quot J).prod (X.O.quot J') ⟶ X.O.quot (J ⊔ J') := ⟨g, by rintro _ ⟨_, _⟩ ⟨⟨m, h, rfl⟩, n, h', rfl⟩; exact ⟨m + -n, add_mem h (neg_mem h'), rfl⟩⟩
  have E : X.ShortExact (f.rTensor M) (g.rTensor M) := by
    refine .of_on (f := Mod.tensorMap F (𝟙 M)) (g := Mod.tensorMap G (𝟙 M)) (fun x _ => ?_) (.of_exact (rTensor_exact M ex onto))
      (.of_surjective (LinearMap.rTensor_surjective M onto))
    by_cases hx : x ∈ X.zeros K
    · exact flat.injOn_rTensor (.of_injective inj) x (z hx)
    obtain ⟨s, m, o⟩ := exists_form hx
    refine Point.injective_iff.2 fun (w : (X.A ⧸ K) ⊗[X.A] M) _ => ⟨_, o, ?_⟩
    exact (algebraMap_smul (X.A ⧸ K) s.val w).symm.trans ((congrArg (· • w) (Ideal.Quotient.eq_zero_iff_mem.2 m)).trans (zero_smul ..))
  obtain ⟨t, e⟩ := (E.exact₂ 0 (X.mapH 0 ((LinearMap.inl ..).rTensor M) a + X.mapH 0 ((LinearMap.inr ..).rTensor M) b)).1 (by
    simp only [map_add, mapH_rTensor, g, LinearMap.coprod_inl, LinearMap.coprod_inr, LinearMap.rTensor_neg, mapH_neg]
    exact add_neg_eq_zero.2 h)
  refine ⟨t, ⟨?_, ?_⟩, fun u ⟨ha, hb⟩ => E.injective ?_⟩
  · simpa [mapH_rTensor, f, restrict] using congrArg (X.mapH 0 ((LinearMap.fst ..).rTensor M)) e
  · simpa [mapH_rTensor, f, restrict] using congrArg (X.mapH 0 ((LinearMap.snd ..).rTensor M)) e
  · rw [e, ← ha, ← hb, restrict, restrict, mapH_rTensor, mapH_rTensor, ← LinearMap.add_apply, ← mapH_add, ← LinearMap.rTensor_add]
    congr 3; exact LinearMap.ext fun _ => Prod.ext (add_zero _).symm (zero_add _).symm

theorem eq_of_restrict [X.Homog J] [X.Homog J'] [X.Homog K] (z : X.zeros K ⊆ C.Z) (l : K ≤ J) (l' : K ≤ J') (e : J ⊓ J' ≤ K) {t u}
    (h : restrict M l t = restrict M l u) (h' : restrict M l' t = restrict M l' u) : t = u :=
  (existsUnique_glue flat z l l' e (by simp only [restrict_restrict])).unique (y₂ := u) ⟨h, h'⟩ ⟨rfl, rfl⟩

variable [X.Projective]

theorem eq_of_patches (K) : ∀ [X.Homog K], X.zeros K ⊆ C.Z → ∀ t u, (∀ (Q : C.Patch) (l : K ≤ Q.J), restrict M l t = restrict M l u) → t = u := by
  refine C.ideal_induction (P := fun K _ => ∀ t u, (∀ (Q : C.Patch) (l : K ≤ Q.J), restrict M l t = restrict M l u) → t = u)
    (fun J _ T base t u h => ?_) (fun J J' _ _ z z' a b t u h => ?_) K
  · exact eq_of_restrict flat (base.trans T.base_subset) le_rfl le_rfl inf_le_left (h ⟨T, J, base⟩ _) (h ⟨T, J, base⟩ _)
  · exact eq_of_restrict flat (fun x h => (x.isPrime.inf_le.1 h).elim (z ·) (z' ·)) inf_le_left inf_le_right le_rfl
      (a _ _ (by simp [restrict_restrict, h])) (b _ _ (by simp [restrict_restrict, h]))

theorem exists_of_patches (m : ∀ Q : C.Patch, X.H 0 ((X.A ⧸ Q.J) ⊗[X.A] M)) (h : ∀ (Q Q' : C.Patch) (l : Q.J ≤ Q'.J), restrict M l (m Q) = m Q')
    (R : Ideal X.A) : ∀ [X.Homog R], X.zeros R ⊆ C.Z → ∀ K [X.Homog K], R ≤ K.radical → ∃ t, ∀ (Q : C.Patch) (l : K ≤ Q.J), restrict M l t = m Q := by
  induction R using WellFoundedGT.induction with | ind R ih
  intro _ z K _ le
  have sub {K : Ideal X.A} (le : R ≤ K.radical) : X.zeros K ⊆ X.zeros R := fun x h => le.trans (x.isPrime.radical_le_iff.2 h)
  by_cases H : ∃ a b : X.Form, a.val * b.val ∈ R ∧ a.val ∉ R.radical ∧ b.val ∉ R
  swap; · exact (C.exists_piece_of_primary z H).elim fun T base => ⟨m ⟨T, K, (sub le).trans base⟩, h ⟨T, K, _⟩⟩
  obtain ⟨a, b, e, ha, hb⟩ := H
  have split (K) [X.Homog K] (le : R ≤ K.radical) : ∃ (J J' : _) (_ : X.Homog J) (_ : X.Homog J'), J ⊓ J' = K ∧ a.val ∈ J.radical ∧ b.val ∈ J'.radical := by
    obtain ⟨i, hi⟩ := le e
    obtain ⟨n, eq⟩ := exists_inf_eq (mul_pow a.val b.val i ▸ hi)
    exact ⟨K ⊔ .span {((a ^ i) ^ n).val}, K ⊔ .span {(b ^ i).val}, inferInstance, inferInstance, eq,
      ⟨i * n, Ideal.mem_sup_right (Ideal.subset_span (pow_mul ..))⟩, i, Ideal.mem_sup_right (Ideal.subset_span rfl)⟩
  have step (s : X.Form) (n : s.val ∉ R) (J) [X.Homog J] (l : K ≤ J) (i : s.val ∈ J.radical) :=
    ih (R ⊔ Ideal.span {s.val}) (left_lt_sup.2 (mt (Ideal.span_singleton_le_iff_mem R).1 n)) ((zeros_anti le_sup_left).trans z) J
      (sup_le (le.trans (Ideal.radical_mono l)) ((Ideal.span_singleton_le_iff_mem _).2 i))
  have on {J} (l : K ≤ J) : X.zeros J ⊆ C.Z := (zeros_anti l).trans ((sub le).trans z)
  have glue (J J') [X.Homog J] [X.Homog J'] (l : K ≤ J) (l' : K ≤ J') (e : J ⊓ J' ≤ K) (i : a.val ∈ J.radical) (j : b.val ∈ J'.radical) :
      ∃ t, ∀ (Q : C.Patch) (l : K ≤ Q.J), J ≤ Q.J ∨ J' ≤ Q.J → restrict M l t = m Q := by
    obtain ⟨⟨u, hu⟩, v, hv⟩ := step a (fun h => ha (Ideal.le_radical h)) J l i, step b hb J' l' j
    obtain ⟨t, ⟨rfl, rfl⟩, -⟩ := existsUnique_glue flat (on le_rfl) l l' e (a := u) (b := v)
      (eq_of_patches flat _ (on (l.trans le_sup_left)) _ _ (by simp [restrict_restrict, hu, hv]))
    exact ⟨t, fun Q _ o => o.elim (fun o => (restrict_restrict ..).symm.trans (hu Q o)) fun o => (restrict_restrict ..).symm.trans (hv Q o)⟩
  obtain ⟨J, J', _, _, e, i, j⟩ := split K le
  obtain ⟨l, l'⟩ := le_inf_iff.1 e.ge
  refine (glue J J' l l' e.le i j).imp fun t ht Q q => ?_
  obtain ⟨L, L', _, _, e', i', j'⟩ := split Q.J (le.trans (Ideal.radical_mono q))
  obtain ⟨r, r'⟩ := le_inf_iff.1 e'.ge
  obtain ⟨u, hu⟩ := glue (J ⊓ L) (J' ⊓ L') (le_inf l (q.trans r)) (le_inf l' (q.trans r')) ((inf_le_inf inf_le_left inf_le_left).trans e.le)
    ((Ideal.radical_inf ..).ge ⟨i, i'⟩) ((Ideal.radical_inf ..).ge ⟨j, j'⟩)
  obtain rfl : t = u := eq_of_restrict flat (on le_rfl) l l' e.le
    (eq_of_patches flat _ (on l) _ _ fun P o => by simp only [restrict_restrict, ht P _ (.inl o), hu P _ (.inl (inf_le_left.trans o))])
    (eq_of_patches flat _ (on l') _ _ fun P o => by simp only [restrict_restrict, ht P _ (.inr o), hu P _ (.inr (inf_le_left.trans o))])
  have key (N) [X.Homog N] (r : Q.J ≤ N) (o : J ⊓ L ≤ N ∨ J' ⊓ L' ≤ N) : restrict M r (restrict M q t) = restrict M r (m Q) :=
    let P : C.Patch := ⟨Q.T, N, (zeros_anti r).trans Q.base⟩
    (restrict_restrict ..).trans ((hu P _ o).trans (h Q P r).symm)
  exact eq_of_restrict flat (on q) r r' e'.le (key L r (.inl inf_le_right)) (key L' r' (.inr inf_le_right))

omit flat in
theorem exists_thickening {D : Type} [SmallCategory D] [Abelian D] {E : X.Sheaf D} [E.RegularNear C.Z] (flat : X.FlatOn C.Z E.el)
    {m : ∀ Q : C.Patch, (E.sec (X.O.quot Q.J)).el} (h : ∀ (Q Q' : C.Patch) (γ : Γ), Q'.T ≤ γ • Q.T → ∀ l : Q.J ≤ Q'.J, E.secLin (shrink l).hom (m Q) = m Q')
    {b : X.G} (d : ∀ Q, m Q ∈ (E.sec (X.O.quot Q.J)).el.deg b) (n : ℕ) :
    ∃ t ∈ (E.sec (X.O.quot (C.I ^ n))).el.deg b, ∀ (Q : C.Patch) (l : C.I ^ n ≤ Q.J), E.secLin (shrink l).hom t = m Q := by
  have (J) [X.Homog J] [HasSat .univ (E.tensor (X.O.quot J))] : ∃ e : X.H 0 ((X.A ⧸ J) ⊗[X.A] E.el) ≃ₗ[X.A] (E.sec (X.O.quot J)).el,
      ∀ t, e (X.toH _ t) = E.sectionOfElement (X.O.quot J) t := let ⟨e, h⟩ := E.exists_secIso (X.O.quot J); ⟨Mod.equiv e, h⟩
  choose e he using this
  have nat {J K} [X.Homog J] [X.Homog K] [HasSat .univ (E.tensor (X.O.quot J))] [HasSat .univ (E.tensor (X.O.quot K))] (l : J ≤ K) (t) :
      (e K).symm (E.secLin (shrink l).hom (e J t)) = restrict E.el l t :=
    natural (e J) (e K) _ _ (fun w => by rw [he, he]; exact E.secLin_sectionOfElement (shrink l).hom w) t
  obtain ⟨t, H⟩ := exists_of_patches flat (fun Q => (e Q.J).symm (m Q)) (fun Q Q' l => by
    rw [← nat, LinearEquiv.apply_symm_apply, secLin_patch h (u := (shrink l).hom) (u' := .id) (Q := Q) (Q' := Q') rfl, secLin_id]; rfl)
    C.I le_rfl (C.I ^ n) fun a h => ⟨n, Ideal.pow_mem_pow h n⟩
  refine ⟨_, Mod.proj_mem _ b (e _ t), fun Q l => ?_⟩
  rw [← Mod.proj_of_mem _ (d Q), ← (e Q.J).symm.injective ((nat l t).trans (H Q l)), ← modMap_secMap_eq_secLin]
  exact (Mod.proj_hom ..).symm

end ArthurParameters.Near
