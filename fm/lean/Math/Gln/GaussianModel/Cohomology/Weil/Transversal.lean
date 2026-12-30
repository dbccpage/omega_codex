import Gln.GaussianModel.Cohomology.Weil.FixedScheme
import Gln.GaussianModel.Cohomology.Motive.CorrespondenceLaws
import Gln.GaussianModel.Cohomology.Variety.SubschemeClass

namespace GaussianCohomology.Weil

open RamanujanBound Variety CategoryTheory RightExact RingTheory.Sequence

variable {k : Type} [Field k] {X Y : Variety k}

theorem acyclic_of_seqAt (f : Map Y X) (y : Y.Point) (l : List X.Form) (I J : Ideal X.A) [X.Homog I] [X.Homog J]
    (e : I ⊔ .ofList (l.map Form.val) = J) (a : f.Acyclic {y} (X.O.quot I)) (r : SeqAt (f.pt y).ideal.primeCompl X.A I (l.map Form.val))
    (p : SeqAt y.ideal.primeCompl Y.A (I.map f.ring) (l.map fun s => f.ring s.val)) : f.Acyclic {y} (X.O.quot J) := by
  induction l generalizing I with
  | nil => obtain rfl : I = J := (by simpa using e); exact a
  | cons s l ih =>
    refine ih (I ⊔ .span {s.val}) (by simpa [sup_assoc] using e) ?_ r.2 (by simpa [Ideal.map_sup, Ideal.map_span] using p.2)
    refine f.acyclic_of_equiv (W := (X.O.quot (I ⊔ Ideal.span {s.val})).twist s.deg) ?_ (.refl _ _)
    refine a.near_cokernel (S := {f.pt y}) (u := (X.O.quot I).mul s)
      (v := Mod.twistMap (Mod.quotMap (𝟙 X.O) I (I ⊔ Ideal.span {s.val}) le_sup_left) s.deg) (f.acyclic_of_equiv a (.refl _ _))
      ⟨injOn_iff.2 ?_, I.mkQ_surjective.forall.2 fun a => ?_, (Submodule.mkQ_surjective _).forall.2 fun a => ⟨I.mkQ a, rfl⟩⟩ ?_ (by rintro _ rfl; rfl)
    · rintro _ rfl
      exact I.mkQ_surjective.forall.2 fun a z => (regAt_ring.1 r.1 a ((Submodule.Quotient.mk_eq_zero I).1 z)).imp
        fun _ h => ⟨h.1, (Submodule.Quotient.mk_eq_zero I).2 h.2⟩
    · refine (Submodule.Quotient.mk_eq_zero (I ⊔ Ideal.span {s.val}) (x := a)).trans ?_
      rw [sup_comm, Ideal.mem_span_singleton_sup, Set.mem_range, I.mkQ_surjective.exists]
      refine exists_congr fun b => .trans ⟨?_, fun h => ⟨_, neg_mem h, by ring⟩⟩ (Submodule.Quotient.eq I (x := s.val * b) (y := a)).symm
      rintro ⟨c, h, rfl⟩; simpa [mul_comm]
    change Y.InjOn {y} (f.pullLin (LinearMap.lsmul X.A (X.A ⧸ I) s.val))
    rw [show f.pullLin (LinearMap.lsmul X.A (X.A ⧸ I) s.val) = LinearMap.lsmul Y.A _ (f.ring s.val) from Map.Pull.ext _ (by simp), injOn_iff_regAt]
    rintro _ rfl
    refine (regAt_equiv (Mod.equiv (f.pullQuot X.O I (I.map f.ring • ⊤) (by simpa using f.span_smul_top X.A I)))).2 (regAt_quot.2 ?_)
    exact (sup_bot_eq (I.map f.ring)).symm ▸ (regAt_equiv (Mod.equiv f.pullStructureSheafIso)).2 p.1

theorem isoOn_quotMap {I J : Ideal X.A} [X.Homog I] [X.Homog J] (l : I ≤ J) {S : Set X.Point}
    (h : ∀ x ∈ S, ∀ g, ∀ a ∈ X.deg g, a ∈ J → ∃ b ∉ x.ideal, b * a ∈ I) : X.IsoOn S (Mod.quotMap (𝟙 X.O) I J l).hom := by
  refine .mk (Mod.injOn_of_deg _ ?_) (.of_surjective (J.mkQ_surjective.forall.2 fun a => ⟨I.mkQ a, rfl⟩))
  rintro x hx g _ ⟨a, ha, rfl⟩ e
  exact (h x hx g a ha (Ideal.Quotient.eq_zero_iff_mem.1 e)).imp fun _ => And.imp_right Ideal.Quotient.eq_zero_iff_mem.2

theorem acyclic_of_finite [Y.Projective] [sm : Y.IsSmooth] {d : ℕ} (p : Y.PureDim d) (f : Map Y X) {J : Ideal X.A} [X.Homog J] (h : X.IsLocalCompleteIntersectionOf J d)
    (fin : ∀ y, f.pt y ∈ X.zeros J → IsMax y) : f.Acyclic .univ (X.O.quot J) := fun i => Set.disjoint_left.2 fun y _ m => by
  have z := supp_quot_ring.le (f.rightExact.supp_tor _ _ m)
  obtain ⟨l, e, rfl⟩ := h (f.pt y) z
  have r := y.isWeaklyRegular_of_height (sm.out.regular y (by simp)) (l := l.map f.form)
    (List.forall_mem_map.2 fun s m => (f.mem_pt s.mem).1 (z (e.mem s m))) fun x le H => by
      have : Ideal.ofList (l.map Form.val) ≤ (f.pt x).ideal :=
        Ideal.span_le.2 (List.forall_mem_map.2 fun s m => (f.mem_pt s.mem).2 (H _ (List.mem_map_of_mem m)))
      rw [p.height_eq, Point.dim_eq_zero.2 (fin x fun a m =>
        let ⟨b, n, m⟩ := e.span a m; ((f.pt x).isPrime.mem_or_mem (this m)).resolve_left (n <| f.pt_mono le ·))]
      simp
  rw [List.map_map] at r
  have a := acyclic_of_seqAt f y l ⊥ _ (bot_sup_eq _) (acyclic_of_flat (.of_linearEquiv (Submodule.quotEquivOfEqBot (⊥ : Ideal X.A) rfl)))
    ((Point.isWeaklyRegular_iff_seqAt _).1 e.regular) (by rw [Ideal.map_bot]; exact (Point.isWeaklyRegular_iff_seqAt _).1 r)
  exact Set.disjoint_left.1 (a.of_like (S := {f.pt y})
    ⟨_, 𝟙 _, _, .of_bijective Function.bijective_id, isoOn_quotMap e.le (by rintro _ rfl _ a -; exact e.span a)⟩ (by rintro _ rfl; rfl) i) rfl m

variable [X.Projective] (Φ : Map X X) [Φ.Linear]

local notation "𝔡" => Map.pair (Map.id X) (Map.id X)

omit [X.Projective] in
theorem fixIdeal_le : Φ.fixIdeal ≤ (𝔡).imageIdeal.map ((Map.id X).pair Φ).ring := Ideal.span_le.2 <| by
  rintro _ ⟨g, a, ha, b, hb, rfl⟩
  have m : (a ⊗ₜ b - b ⊗ₜ a : TensorProduct k X.A X.A) ∈ (X.prod X).deg (g, g) :=
    sub_mem (Submodule.apply_mem_map₂ _ ha hb) (Submodule.apply_mem_map₂ _ hb ha)
  exact Set.mem_of_eq_of_mem (map_sub ((Map.id X).pair Φ).ring (a ⊗ₜ b) (b ⊗ₜ a)).symm <| Ideal.mem_map_of_mem ((Map.id X).pair Φ).ring <|
    ((𝔡).mem_imageIdeal m).2 ((map_sub (𝔡).ring (a ⊗ₜ b) (b ⊗ₜ a)).trans (sub_eq_zero.2 (mul_comm a b)))

theorem exists_mul_mem_fixIdeal (x : X.Point) {a : X.A} (h : a ∈ (𝔡).imageIdeal.map ((Map.id X).pair Φ).ring) : ∃ b ∉ x.ideal, b * a ∈ Φ.fixIdeal := by
  refine Point.algebraMap_mem_map.1 (Ideal.mem_comap.1 (Ideal.map_le_iff_le_comap.2 (le_of_forms fun c m => Point.algebraMap_mem_map.2 ?_) h))
  obtain ⟨e, he⟩ := X.exists_ample
  obtain ⟨n, ⟨s, hs, ns⟩, t, ht, nt⟩ := ((he x c.deg.2).and (he (Φ.pt x) 0)).exists
  refine ⟨_, x.isPrime.mul_notMem ns ((Φ.mem_pt ht).not.1 nt), ?_⟩
  let P (c : (X.prod X).A) := s * Φ.ring t * ((Map.id X).pair Φ).ring c - t * Φ.ring s * (𝔡).ring c ∈ Φ.fixIdeal
  have : P c.val := prod_induction (C := P) c.mem (fun a _ b hb => by
    change s * Φ.ring t * (a * Φ.ring b) - t * Φ.ring s * (a * b) ∈ _
    convert Φ.fixIdeal.mul_mem_left a (Ideal.subset_span ⟨_, s, hs, b * t, X.mul_mem hb ht, rfl⟩) using 1
    rw [map_mul]; ring) fun (a b : (X.prod X).A) m n => by simpa only [P, RingHom.map_add (α := (X.prod X).A) _ a b, mul_add, add_sub_add_comm] using add_mem m n
  simpa only [P, (𝔡).imageIdeal_eq_zero m, mul_zero, sub_zero] using this

open ClassSpace CorrespondenceSpace in
theorem trace_frobenius (R : Type) [GaussianFoundations.Laurent.OpField R] [Algebra k R] [X.IsSmooth] {q d : ℕ} (p : X.PureDim d) (h : Φ.IsFrobenius q)
    (sp : Polynomial.Splits (.X ^ q - .X : Polynomial k)) : trace (graph Φ : CorrespondenceSpace X X R) = Φ.fixed.ncard := by
  have a := acyclic_of_finite p ((Map.id X).pair Φ) ((𝔡).isLocalCompleteIntersectionOf_imageIdeal (p.prod p) p)
    fun y m => h.isMax sp ((fixIdeal_le Φ).trans ((Map.le_pt _).1 m))
  have quot {Y : Variety k} (f : Map X Y) (J : Ideal Y.A) [Y.Homog J] : ord R (f.pull (Y.O.quot J)) = ord R (X.O.quot (J.map f.ring)) :=
    ord_congr <| f.pullIsoOf (Y.O.quot J) (X.O.quot (J.map f.ring)) (J.mapQ (J.map f.ring) f.ring.toSemilinearMap fun _ => Ideal.mem_map_of_mem f.ring)
      (by rintro g _ ⟨a, m, rfl⟩; exact ⟨_, f.map_mem m, rfl⟩)
      (fun S h => (Submodule.mkQ_surjective _).forall.2 fun a => by
        convert S.smul_mem a (h (J.mkQ 1)) using 1; exact congrArg (Submodule.mkQ _) (show a = a * f.ring 1 by simp)) <| by
      have (a : Y.A) : f.ring a • f.toPull (Y.A ⧸ J) (J.mkQ 1) = f.toPull _ (J.mkQ a) := by rw [← map_smulₛₗ, ← map_smul, smul_eq_mul, mul_one]
      exact ⟨(J.map f.ring).liftQ (.toSpanSingleton X.A _ (f.toPull (Y.A ⧸ J) (J.mkQ 1))) (Ideal.map_le_iff_le_comap.2 fun a m =>
        (this a).trans ((congrArg _ ((Submodule.Quotient.mk_eq_zero J).2 m)).trans (map_zero _))), J.mkQ_surjective.forall.2 this⟩
  rw [trace_graph, Δ_def, push_immersion_one, pull_ord_of_acyclic _ .of_finite a, quot,
    ← ord_of_isoOn _ (isoOn_quotMap (fixIdeal_le Φ) fun x _ _ _ _ => exists_mul_mem_fixIdeal Φ x), chi_ord .of_finite, h.euler_fixed sp, Int.cast_natCast]

end GaussianCohomology.Weil
