import Gln.GaussianModel.Cohomology.GenericFibre.FibreRing
import Gln.GaussianModel.Cohomology.Classes.BaseChange.GroundRing
import Gln.GaussianModel.Cohomology.Classes.CartesianSquares.Defs
import Gln.GaussianModel.Cohomology.Classes.LineBundles.Point

noncomputable section
namespace RamanujanBound.Variety.Map.GenericFibre
open GaussianCohomology Function CategoryTheory

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' W : Variety k} {Y Y' : Variety K} {σ : Type}
  {j : Map Y X} {j' : Map Y' X'} {x : X.System (Option σ)} {x' : X'.System (Option σ)} {t : σ → K}

theorem of_prod [Finite σ] {j : Map Y (W.prod (space k (Option σ)))} {x : (W.prod (space k (Option σ))).System (Option σ)} (v : Variables k t)
    (g : ((W.fst _).comp j).Ground (algebraMap k K)) (d : x.deg = (W.snd (space k (Option σ))).deg (1 : ℤ))
    (r : ∀ a, x.val a = (W.snd (space k (Option σ))).ring (MvPolynomial.X a)) (z : j.deg x.deg = 0)
    (e : ∀ a, j.ring (x.val a) = algebraMap K Y.A (a.elim 1 t)) : j.GenericFibre x t := by
  have split (a : (W.prod (space k (Option σ))).G) : (W.fst _).deg a.1 + (show ℤ from a.2) • x.deg = a :=
    d ▸ Prod.ext (show a.1 + (show ℤ from a.2) • 0 = _ by simp) ((zero_add _).trans (mul_one (M := ℤ) _))
  refine ⟨v, fun h => one_ne_zero (α := ℤ) congr($(d.symm.trans h).2), .of_comp g.bijective.2, fun {a} => ⟨fun h => ⟨a.2, ?_⟩, by rintro ⟨n, rfl⟩; simp [z]⟩,
    (Ideal.map_mono (Ideal.mul_le_inf.trans inf_le_left)).trans ((Ideal.map_map ..).trans_le g.irr_le), e,
    Algebra.eq_top_iff.2 fun b => g.induces.induced.induction b 
      (fun c a => Subalgebra.smul_mem _ (Algebra.subset_adjoin (Set.mem_range_self (f := j.ring) ((W.fst _).ring a))) c) fun _ _ => add_mem,
    fun B _ _ f lin val => ?_⟩
  · rw [← split a, map_add, map_zsmul, z, smul_zero, add_zero] at h
    simpa only [(map_eq_zero_iff _ g.bijective.1).1 h, map_zero, zero_add] using split a
  let f₁ := f.comp (W.fst _).ring
  obtain ⟨φ, q⟩ : ∃ φ : Y.A →ₗ[K] B, ∀ a, φ (((W.fst _).comp j).ring a) = f₁ a := ⟨_, g.induces.induced.lift_apply
    (⟨⟨f₁, f₁.map_add⟩, fun c a => show f₁ _ = _ • f₁ a by rw [Algebra.smul_def, Algebra.smul_def, ← lin]; exact f₁.map_mul ..⟩ : W.A →ₛₗ[algebraMap k K] B)⟩
  have ind {C : Y.A → Prop} b (smul : ∀ (c : K) a, C (c • ((W.fst _).comp j).ring a)) add : C b := g.induces.induced.induction b smul add
  let ψ : Y.A →ₐ[K] B := .ofLinearMap φ (by simpa only [map_one] using q 1) fun a b => by
    refine ind (C := fun a => φ (a * b) = φ a * φ b) a (fun c a => ?_) (by simp +contextual [add_mul])
    refine ind (C := fun b => φ (c • _ * b) = φ (c • _) * φ b) b (fun c b => ?_) (by simp +contextual only [mul_add, map_add, implies_true])
    simp only [smul_mul_smul_comm, ← map_mul, map_smul, q]
  have : (ψ.toRingHom.comp j.ring).comp (W.snd _).ring = f.comp (W.snd _).ring := MvPolynomial.ringHom_ext
    (fun c => show ψ (j.ring ((W.snd _).ring (algebraMap k _ c))) = f ((W.snd _).ring (algebraMap k _ c)) by rw [Map.Linear.commutes]; exact q (algebraMap k _ c))
    fun a => (congrArg (ψ <| j.ring ·) (r a)).symm.trans (.trans (by rw [e, val, ψ.commutes]) (congrArg f (r a)))
  exact ⟨ψ, RingHom.congr_fun (Algebra.TensorProduct.ringHom_ext (f := ψ.toRingHom.comp j.ring) (g := f) (RingHom.ext q) this)⟩

theorem cut (h : j.GenericFibre x t) {f : Map X' X} {f' : Map Y' Y} [f.Linear] [f'.Linear] {I : Ideal X.A} (c : f.Cuts I) (c' : f'.Cuts (I.map j.ring))
    (w : f.comp j' = j.comp f') (d : x'.deg = f.deg x.deg) (r : ∀ a, x'.val a = f.ring (x.val a)) : j'.GenericFibre x' t := by
  have wd g : j'.deg (f.deg g) = f'.deg (j.deg g) := congr(($w).deg g)
  have wr a : j'.ring (f.ring a) = f'.ring (j.ring a) := congr(($w).ring a)
  refine ⟨h.vars, by simpa [d, map_eq_zero_iff _ c.deg.1] using h.ne_zero, fun b => ?_, @(c.deg.2.forall.2 fun g => ?_), ?_,
    by simp [r, wr, h.ring_val, Map.Linear.commutes], Algebra.eq_top_iff.2 (c'.surj.forall.2 fun b => ?_), fun B _ _ φ lin val => ?_⟩
  · obtain ⟨g, rfl⟩ := c'.deg.2.comp h.deg_surjective b; exact ⟨_, wd g⟩
  · simp only [wd, map_eq_zero_iff _ c'.deg.1, h.deg_eq_zero, d, ← map_zsmul, c.deg.1.eq_iff]
  · refine (Ideal.map_mono f.irr_le).trans ((Ideal.map_radical_le _).trans (Ideal.radical_le_radical_iff.2 ?_))
    rw [Ideal.map_map, show j'.ring.comp f.ring = f'.ring.comp j.ring from RingHom.ext wr, ← Ideal.map_map]
    exact (Ideal.map_mono h.irr_le).trans ((Ideal.map_radical_le _).trans (Ideal.radical_le_radical_iff.2 c'.irr_le))
  · exact Algebra.adjoin_le (S := (Algebra.adjoin K (.range j'.ring)).comap f'.alg) (Set.range_subset_iff.2 fun a => Algebra.subset_adjoin ⟨_, wr a⟩)
      (h.adjoin.ge (Set.mem_univ b))
  obtain ⟨ψ, e⟩ := h.lift B (φ.comp f.ring) (by simpa [Map.Linear.commutes]) (by simpa [← r])
  have le : RingHom.ker f'.ring ≤ RingHom.ker ψ.toRingHom := c'.ker.trans_le (Ideal.map_le_iff_le_comap.2 fun a m => by simp [e, RingHom.mem_ker.1 (c.ker.ge m)])
  exact ⟨f'.alg.liftOfSurjective c'.surj ψ le, c.surj.forall.2 fun a => wr a ▸ (f'.alg.liftOfSurjective_apply ..).trans (e a)⟩

theorem exists_point [Finite σ] (v : Variables k t) : ∃ (j : Map (point K) (space k (Option σ))) (x : _) (_ : j.Linear), j.GenericFibre x t ∧ x.deg = (1 : ℤ) ∧
    x.val = MvPolynomial.X := by
  let e := MvPolynomial.aeval (R := k) fun a : Option σ => a.elim 1 t
  have o := ordinary_space k (Option σ)
  refine ⟨⟨e.toRingHom, 0, fun _ => trivial, le_top.trans ((Ideal.eq_top_iff_one _).2 ?_).ge⟩, ⟨(1 : ℤ), MvPolynomial.X, o.mem, Ideal.le_radical.trans o.irr.le⟩,
    ⟨e.commutes⟩, ⟨v, one_ne_zero (α := ℤ), fun _ => ⟨0, rfl⟩, fun {g} => iff_of_true rfl ⟨g, mul_one (M := ℤ) g⟩, le_top.trans Ideal.le_radical,
      MvPolynomial.aeval_X (S₁ := K) _, Algebra.eq_top_iff.2 fun c => Subalgebra.algebraMap_mem _ (c : K), fun B _ _ f lin val => ⟨Algebra.ofId K B, ?_⟩⟩, rfl, rfl⟩
  · exact Set.mem_of_eq_of_mem (MvPolynomial.aeval_X (fun a : Option σ => a.elim 1 t) none).symm
      (Ideal.map_radical_le e.toRingHom (Ideal.mem_map_of_mem _ (o.polarises.mem_radical (o.mem none))))
  · exact RingHom.congr_fun (MvPolynomial.ringHom_ext (f := (algebraMap K B).comp e.toRingHom) (g := f)
      (fun c => .trans (by simp [e]) (lin c).symm) fun a => .trans (by simp [e]) (val a).symm)

variable [j.Linear] (h : j.GenericFibre x t)
include h

theorem ring_aeval (p : MvPolynomial σ k) : j.ring (p.aeval fun a => x.val (some a)) = algebraMap K Y.A (p.aeval t) := by
  induction p using MvPolynomial.induction_on <;> simp [Map.Linear.commutes, h.ring_val, *]

theorem exists_of_toPull_eq_zero {M : Type} [AddCommGroup M] [Module X.A M] {m : M} (z : j.toPull M m = 0) :
    ∃ a n, IsUnit (j.ring a) ∧ a • m = x.val none • n - n := by
  let I := Ideal.span {x.val none - 1}
  let f := (Ideal.Quotient.mk I).comp (MvPolynomial.aeval (R := k) fun a => x.val (some a)).toRingHom
  let T := (nonZeroDivisors (MvPolynomial σ k)).map f
  let _ := (MvPolynomial.aeval (R := k) t).toAlgebra
  have := (faithfulSMul_iff_algebraMap_injective (MvPolynomial σ k) K).2 h.vars.indep
  have := IsFractionRing.of_field (MvPolynomial σ k) K fun c => (h.vars.frac c).imp fun _ => .imp fun _ => .symm
  obtain ⟨φ, e⟩ : ∃ φ : K →+* Localization T, ∀ p : MvPolynomial σ k, φ (p.aeval t) = algebraMap _ _ (f p) :=
    ⟨_, IsLocalization.map_eq (S := K) (Q := Localization T) (Submonoid.le_comap_map (nonZeroDivisors _) (f := f))⟩
  obtain ⟨g, e⟩ : ∃ g : Y.A →+* Localization T, ∀ a, g (j.ring a) = algebraMap _ _ (Ideal.Quotient.mk I a) :=
    let _ := φ.toAlgebra
    let ⟨g, e⟩ := h.lift (Localization T) ((algebraMap _ _).comp (Ideal.Quotient.mk I)) (fun c => show _ = φ _ by simpa [f] using (e (.C c)).symm)
      (Option.rec ((congrArg (algebraMap _ _) (Ideal.Quotient.eq (I := I) |>.2 (Ideal.mem_span_singleton_self _))).trans ((map_one _).trans φ.map_one.symm))
        fun a => show _ = φ _ by simpa [f] using (e (.X a)).symm)
    ⟨g, e⟩
  let _ := Module.compHom (LocalizedModule T (M ⧸ I • (⊤ : Submodule X.A M))) g
  let ι := LocalizedModule.mkLinearMap T (M ⧸ I • (⊤ : Submodule X.A M))
  let u : M →ₛₗ[j.ring] LocalizedModule T (M ⧸ I • (⊤ : Submodule X.A M)) := ⟨⟨fun m => ι (Submodule.Quotient.mk m), by simp⟩, fun a m =>
    (ι.map_smul (Ideal.Quotient.mk I a) (Submodule.Quotient.mk m)).trans 
      (show _ = g (j.ring a) • ι (Submodule.Quotient.mk m) by rw [e, algebraMap_smul])⟩
  obtain ⟨⟨_, p, n, rfl⟩, q⟩ := (IsLocalizedModule.eq_zero_iff T ι).1 ((j.descLin_toPull u m).symm.trans (by rw [z, map_zero]))
  have q := (Submodule.Quotient.mk_eq_zero (I • ⊤) (x := (p.aeval fun a => x.val (some a)) • m)).1 q
  obtain ⟨w, -, q⟩ := (Submodule.ideal_span_singleton_smul ..).le q
  exact ⟨_, w, h.ring_aeval p ▸ (IsLocalization.map_units K (⟨p, n⟩ : nonZeroDivisors _)).map (algebraMap K Y.A), q.symm.trans (by simp [sub_smul])⟩

theorem injective_pull {M N : X.Mod} (u : M ⟶ N) (i : Function.Injective u.hom) : Function.Injective (j.pullLin u.hom) := by
  have frac (v : j.Pull M) : ∃ a m, IsUnit (j.ring a) ∧ j.ring a • v = j.toPull M m := by
    have add {v w : j.Pull M} : (∃ a m, IsUnit (j.ring a) ∧ j.ring a • v = j.toPull M m) → (∃ a m, IsUnit (j.ring a) ∧ j.ring a • w = j.toPull M m) →
        ∃ a m, IsUnit (j.ring a) ∧ j.ring a • (v + w) = j.toPull M m := fun ⟨a, m, u, e⟩ ⟨b, n, u', e'⟩ =>
      ⟨a * b, b • m + a • n, by simp [u, u'], by simp only [map_add, map_smulₛₗ, ← e, ← e', map_mul]; module⟩
    refine Pull.induction j (fun m => ⟨1, m, by simp⟩) (fun _ _ => add) (fun b v ⟨a, m, u, e⟩ => ?_) v
    refine h.induction b (fun c b => ?_) fun _ _ p q => by rw [add_smul]; exact add p q
    obtain ⟨p, q, rfl⟩ := h.vars.frac c
    by_cases z : q.aeval t = 0; · exact ⟨1, 0, by simp [z]⟩
    refine ⟨(q.aeval fun a => x.val (some a)) * a, (p.aeval fun a => x.val (some a)) • b • m, by rw [map_mul, h.ring_aeval]; exact ((Ne.isUnit z).map _).mul u, ?_⟩
    simp only [map_smulₛₗ, map_mul, h.ring_aeval, ← e, Algebra.smul_def]
    nth_rw 2 [← mul_div_cancel₀ (p.aeval t) z]
    rw [map_mul]; module
  refine (injective_iff_map_eq_zero _).2 fun v z => ?_
  obtain ⟨a, m, unit, e⟩ := frac v
  obtain ⟨b, n, unit', q⟩ := h.exists_of_toPull_eq_zero (m := u m) (by rw [← pullLin_toPull, ← e, map_smul, z, smul_zero])
  obtain ⟨w, rfl⟩ := (Submodule.Quotient.mk_eq_zero _).1 <| h.eq_zero_of_fixed (.coker u) (m := Submodule.Quotient.mk n) <|
    (Submodule.Quotient.eq _).2 ⟨_, (u.hom.map_smul b m).trans q⟩
  rw [← unit.smul_eq_zero, e, ← unit'.smul_eq_zero, ← map_smulₛₗ, @i (b • m) (x.val none • w - w) (by simpa)]
  simp [h.ring_none]

end RamanujanBound.Variety.Map.GenericFibre
