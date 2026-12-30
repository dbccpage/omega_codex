import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.AuxiliaryLines
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasureDefs
noncomputable section
namespace ArtinAllFields.Kron.AffineCocycles
open Matrix Filter Topology
open ArtinSoluble.Z.K (Af Pl idem cob prism)
variable {E J A : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [CommRing A] {P : Set (Pl E)} {χ : Eˣ →* A} {μ : Set (Af E) → A}
  {n : ℕ} (o : Fin n ≃ J) (Z : Aux P) (Λ : Lim A)

theorem mem_coord (T : Finset (Fin n)) (f : J → E) : f ∈ Submodule.span E ((fun i => Pi.single (o i) 1) '' T) ↔ ∀ i ∉ T, f (o i) = 0 := by
  have := Pi.mem_spanSubset_iff (s := o '' T) (v := f)
  simpa only [Pi.spanSubset, Set.image_image, Pi.basisFun_apply, o.surjective.forall, o.injective.mem_set_image, Finset.mem_coe] using this

theorem cube_order {m} (o' : Fin m ≃ J) : ∃ u : ℤˣ, ∀ (c : List (LVx E J) → _ → A) U, cube o c U = (u : ℤ) * cube o' c U := by
  obtain rfl := Fin.equiv_iff_eq.1 ⟨o.trans o'.symm⟩
  refine ⟨Equiv.Perm.sign (o.trans o'.symm), fun c U => ?_⟩
  rw [cube, cube, ← zsmul_eq_mul, ← kuhn_perm]; simp [Set.image_image]

theorem test_pi [Nonempty J] {U} (t : IsTest (Set.univ.pi fun _ : J => (punct P : Set (Af E))) U) : IsTest (punct P) U :=
  t.mono fun _ a => (a (Classical.arbitrary J) trivial).imp (fun n e => n (congrFun e _)) fun n e => n (congrFun e _)

theorem symbol_congr [Nonempty J] {c c'} (k : (lin J P χ).IsExact fun s U => c s U - c' s U) (h : HasSymbol P μ c) : HasSymbol P μ c' := by
  obtain ⟨b, hb, e⟩ := k
  suffices ∀ {n} (o : Fin n ≃ J) {U}, IsTest (Set.univ.pi fun _ => punct P) U → cube o c U = cube o c' U from
    h.imp fun u h => ⟨h.dist.congr fun U t => by rw [this _ t], fun U t => by rw [← h.pi U t, this _ (.pi t)]⟩
  rintro (_ | n) o U t
  · exact (o.symm (Classical.arbitrary J)).elim0
  rw [cube, cube, ← sub_eq_zero, ← kuhn_sub, kuhn_congr fun s _ _ => e s U trivial (test_pi t), kuhn_cob]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [kuhn_eq_zero, kuhn_eq_zero, sub_zero, smul_zero] <;> refine fun s _ v => hb.supp s U trivial (test_pi t) (Set.disjoint_left.2 fun z a m => ?_)
  · refine (t.sub a (o i) trivial).2 ?_
    simpa using m.2 (Pi.single (o i) 1) (List.forall_mem_map.2 fun w a f b => by obtain ⟨T, rfl⟩ := v w a; simpa using (mem_coord o _ _).1 b i)
  · refine (t.sub a (o i) trivial).1 ?_
    simpa using m.1 (Pi.single (o i) 1) (List.forall_mem_map.2 fun w a => by obtain ⟨T, rfl⟩ := v w a; exact Submodule.subset_span ⟨i, by simp, rfl⟩)

abbrev Aux.cl (c : List (LVx E (Bool ⊕ J)) → Set (Bool ⊕ J → Af E) → A) := op Λ Z.f Z.D (view P) c

theorem cube_cl : ∃ o' : Fin (n + 2) ≃ Bool ⊕ J, ∀ c U,
    cube o (fun s => Z.cl Λ c (s.map (·, 0))) U = Λ.L fun i => cube o' c (Z.D i ∩ (· ∘ .inr) ⁻¹' U) := by
  obtain ⟨o', h0, h1, h2⟩ : ∃ o' : Fin (n + 2) ≃ Bool ⊕ J, o' 0 = .inl false ∧ o' (Fin.succ 0) = .inl true ∧ ∀ i : Fin n, o' i.succ.succ = .inr (o i) :=
    ⟨⟨Fin.cons (.inl false) (Fin.cons (.inl true) fun i => .inr (o i)), Sum.elim (cond · (Fin.succ 0) 0) fun j => (o.symm j).succ.succ,
      by simp [Function.LeftInverse, Fin.forall_fin_succ], by rintro ((_ | _) | j) <;> simp⟩, rfl, rfl, fun _ => rfl⟩
  refine ⟨o', fun c U => ?_⟩
  let F (w : SquareVertex × LVx E J) : LVx E (Bool ⊕ J) := (up w.2.1, sumSub (.refl _) (corner w.1) w.2.2)
  let C (r) := Λ.L fun i => c r (Z.D i ∩ (· ∘ .inr) ⁻¹' U)
  have e (s : List _) : Z.cl Λ c (s.map (·, 0)) U = prism (false, ·) (true, ·) (prism (F ∘ side false) (F ∘ side true) C) s := by
    rw [← funext (prism_comp (side false) (side true) · F C), Aux.cl, op, Lim.val_map]
    cases s
    · rfl
    exact slant_congr fun r _ => by unfold view; simp [C, F, Aux.f, big, Function.comp_def]
  have k (v : Finset (Fin (n + 2)) → _) : (Λ.L fun i => kuhn (c · (Z.D i ∩ (· ∘ .inr) ⁻¹' U)) v) = kuhn C v := by
    rw [← map_kuhn]; congr 1; ext i; rw [kuhn_apply]
  have m (q) (G : Submodule E (J → E)) (f) : f ∈ sumSub (.refl _) (corner q) G ↔ (∀ k, q k = false → f (.inl k) = 0) ∧ f ∘ .inr ∈ G := .rfl
  simp only [cube, e, k]
  refine ((kuhn_succ C _ _ (fun T => (decide (0 ∈ T), 1, .span E ((fun i => Pi.single (o i) 1) '' ({i | i.succ ∈ T} : Finset (Fin n))))) ?_ ?_).trans
    (kuhn_succ _ _ _ _ (by simp) (by simp))).symm <;>
  · refine fun T => Prod.ext (Units.ext (by simp [F, side, up_val])) (Submodule.ext fun f => ?_)
    simp only [F, Function.comp_apply, side, m, mem_coord, Fin.forall_fin_succ, h0, h1, h2]
    simp [-Fin.succ_zero_eq_one, -Fin.succ_zero_eq_one', and_assoc]

theorem symbol_cl (one : Λ.L (fun i => μ (Z.B i) ^ 2) = 1) {c} (k : (lin (Bool ⊕ J) P χ).IsCochain c) (h : HasSymbol P μ c) :
    HasSymbol P μ fun s => Z.cl Λ c (s.map (·, 0)) := by
  obtain ⟨u, h⟩ := h
  obtain ⟨o, e⟩ := cube_cl (Fintype.equivFin J).symm Z Λ
  obtain ⟨v, hv⟩ := cube_order (E := E) (A := A) (Fintype.equivFin _).symm o
  refine ⟨u * v, (IsDist.kuhn fun s _ => (((Z.lift J χ).cochain Λ k).dist _ ?_).mono le_top).const_mul _, fun U t => ?_⟩
  · exact List.forall_mem_map.2 fun _ _ => List.forall_mem_map.2 fun _ _ => along_sub along_zero along_zero
  rw [e, ← l_mul, ← mul_one (∏ _, _), ← one, ← l_mul]
  congr 1; ext i
  have := h.pi (Sum.elim (fun _ => Z.B i) U) (Sum.forall.2 ⟨fun _ => Z.test i, t⟩)
  rw [show Set.univ.pi (Sum.elim (fun _ => Z.B i) U) = Z.D i ∩ (· ∘ .inr) ⁻¹' Set.univ.pi U by ext; simp [Aux.D], hv] at this
  push_cast; rw [mul_assoc, this]; simp [mul_comm]

end ArtinAllFields.Kron.AffineCocycles
