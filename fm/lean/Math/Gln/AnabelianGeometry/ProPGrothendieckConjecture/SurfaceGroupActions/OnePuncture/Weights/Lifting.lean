import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.NormalClosureDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.RepresentationDeformations.UniformAction.BasePoint

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K
open AbsoluteGrothendieck AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.SecondMomentDistributions Filter Topology
open ProPGrothendieck.SurfaceGroupOuterActions.C (isBasePointData isFrameBelow trivialModPSubgroup infinite_range_cyclotomicChar_comp isOpen_trivialModPSubgroup mem_trivialModPSubgroup_of_generators)
section
variable {p : ℕ} [Fact p.Prime] {Q R E Γ : Type} [Group Q] [TopologicalSpace Q] [Group R] [TopologicalSpace R] [T2Space R] [Group E] [TopologicalSpace E] [CompactSpace E] [Group Γ] [TopologicalSpace Γ]
theorem exists_continuous_lift_of_surjective {s : E →* R} {f : E →* Γ} (c : Continuous s) (j : Function.Surjective s) (d : Continuous f) (h : ∀ e, s e = 1 → f e = 1) : ∃ t : R →* Γ, Continuous t ∧ ∀ e, t (s e) = f e :=
  have k := s.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv j) ⟨f, h⟩
  ⟨_, (c.isClosedMap.isQuotientMap c j).continuous_iff.2 (d.congr fun e => (k e).symm), k⟩
variable [IsTopologicalGroup E] [IsTopologicalGroup Γ] [T2Space Γ] {π : E →* Γ} {r : Γ →* padicAbsGaloisGroup p} {B : Subgroup Γ} {In : Γ → Prop}
theorem isOpenMap_of_isOpen_range₂ (c : Continuous π) (o : IsOpen (π.range : Set Γ)) : IsOpenMap π :=
  have d : Continuous π.rangeRestrict := c.subtype_mk _
  have := π.rangeRestrict_surjective.compactSpace d
  o.isOpenMap_subtype_val.comp (π.rangeRestrict.isOpenMap_of_sigmaCompact π.rangeRestrict_surjective d)
variable [TotallyDisconnectedSpace R]
omit [IsTopologicalGroup Γ] [T2Space Γ] in
theorem lift_kernel_normal_closed_cyclotomic (hp : p ≠ 2) (P : isBasePointData r B In) {κ : E →* MulAut R} (ck : Continuous fun x : E × R => κ x.1 x.2) (c : Continuous π) (o : IsOpen (π.range : Set Γ)) :
    ∃ (F : Type) (_ : Group F) (_ : TopologicalSpace F) (_ : IsTopologicalGroup F) (_ : CompactSpace F) (_ : T2Space F) (_ : TotallyDisconnectedSpace F) (s : E →* F) (k : F →* MulAut R) (rb : F →* padicAbsGaloisGroup p),
      Continuous s ∧ Function.Surjective s ∧ Continuous rb ∧ (∀ e, k (s e) = κ e) ∧ (∀ e, rb (s e) = r (π e)) ∧ (∀ x, k x = 1 → rb x = 1 → x = 1) ∧
      (Continuous (padicCyclotomicChar.comp rb) ∧ Continuous fun x : F × R => k x.1 x.2) ∧ rb.ker.Normal ∧ IsClosed (rb.ker : Set F) ∧ rb.ker ≤ (padicCyclotomicChar.comp rb).ker ∧ Infinite (padicCyclotomicChar.comp rb).range := by
  let K := (κ.prod (r.comp π)).ker
  let k : E ⧸ K →* MulAut R := QuotientGroup.lift K κ fun _ m => congrArg Prod.fst m
  let rb : E ⧸ K →* padicAbsGaloisGroup p := QuotientGroup.lift K (r.comp π) fun _ m => congrArg Prod.snd m
  have oq := QuotientGroup.isOpenQuotientMap_mk (N := K)
  have c1 : Continuous fun x : (E ⧸ K) × R => k x.1 x.2 := (oq.prodMap .id).continuous_comp_iff.1 ck
  have c2 : Continuous rb := oq.continuous_comp_iff.1 (P.cr.comp c)
  have ij : ∀ x, k x = 1 → rb x = 1 → x = 1 := oq.surjective.forall.2 fun e u v => (QuotientGroup.eq_one_iff e).2 (Prod.ext u v)
  let F : E ⧸ K → (R → R) × padicAbsGaloisGroup p := fun x => (k x, rb x)
  have cF : Continuous F := (continuous_pi fun q => c1.comp (Continuous.prodMk_left q)).prodMk c2
  have iF : Function.Injective F := fun x y e => inv_mul_eq_one.1 (ij _ (by simp [DFunLike.coe_injective (congrArg Prod.fst e : (k x : R → R) = k y)]) (by rw [map_mul, map_inv]; exact inv_mul_eq_one.2 (congrArg Prod.snd e)))
  have cc : Continuous (padicCyclotomicChar : padicAbsGaloisGroup p → ℤ_[p]ˣ) := Units.continuous_iff.2 ⟨padicCyclotomicChar_cont, by simp only [← map_inv]; exact padicCyclotomicChar_cont.comp continuous_inv⟩
  refine ⟨E ⧸ K, _, _, inferInstance, inferInstance, .of_injective_continuous iF cF, ⟨isTotallyDisconnected_of_image cF.continuousOn iF (isTotallyDisconnected_of_totallyDisconnectedSpace _)⟩,
    QuotientGroup.mk' K, k, rb, oq.continuous, oq.surjective, c2, fun _ => rfl, fun _ => rfl, ij, ⟨cc.comp c2, c1⟩, inferInstance, isClosed_singleton.preimage c2,
    fun x m => show padicCyclotomicChar (rb x) = 1 by rw [m, map_one], infinite_range_cyclotomicChar_comp hp ?_⟩
  filter_upwards [P.nb _ (o.mem_nhds ⟨1, map_one π⟩)]
  rintro _ ⟨_, ⟨e, rfl⟩, -, rfl⟩; exact ⟨e, rfl⟩
variable [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q] [IsTopologicalGroup R] [CompactSpace R] {g : ℕ} {a b : Fin g → Q} {u : Multiplicative ℤ_[p] →* Q} {q : Q →* R}
  {j : Q →* E} {κ : E →* MulAut Q} {κ' : E →* MulAut R}
theorem Wg_comp_preimage (wt : WeightsFromThreeFrames) (hp : p ≠ 2) (hP : ProP p Q) (hR : ProP p R) (f1 : SurfaceActionLimitTower.F1 p a b) (sf : IsProPSurfaceGroup p (q ∘ a) (q ∘ b)) (cu : Continuous u) (u1 : u (.ofAdd 1) = rel a b)
    (nm : ∀ d, d * rel a b * d⁻¹ ∈ u.range → d ∈ u.range) (cq : Continuous q) (sq : Function.Surjective q) (P : isBasePointData r B In) (cj : Continuous j) (ck : Continuous fun x : E × Q => κ x.1 x.2)
    (ck' : Continuous fun x : E × R => κ' x.1 x.2) (kq : ∀ e y, q (κ e y) = κ' e (q y)) (c : Continuous π) (o : IsOpen (π.range : Set Γ)) (i1 : ∀ e q, j (κ e q) = e * j q * e⁻¹)
    (i2 : ∀ q, κ (j q) = MulAut.conj q) (i3 : ∀ q, π (j q) = 1) (ine : ∀ e, In (π e) → ∃ q, κ e = MulAut.conj q)
    (tw : ∀ e, ∃ d, ∀ s, κ e (u (.ofAdd s)) = d * u (.ofAdd (padicCyclotomicChar (r (π e)) * s)) * d⁻¹)
    (h2 : ∀ (e : E) (l m : Q →* Multiplicative ℤ_[p]), Continuous l → Continuous m → om p (κ e ∘ a) (κ e ∘ b) l m = padicCyclotomicChar (r (π e)) * om p a b l m) (sm : ∀ e, e ∈ trivialModPSubgroup p κ ∧ e ∈ trivialModPSubgroup p κ')
    (N : ℕ) (hN : ∀ v w : Fin g → R, (∀ l m : R →* Multiplicative ℤ_[p], Continuous l → Continuous m → om p v w l m = om p (q ∘ a) (q ∘ b) l m) →
      (∀ l : R →* Multiplicative ℤ_[p], Continuous l → ∀ i, (p : ℤ_[p]) ^ N ∣ (l (v i / q (a i))).toAdd ∧ (p : ℤ_[p]) ^ N ∣ (l (w i / q (b i))).toAdd) →
      ∃ e, r (π e) = 1 ∧ ∀ l : R →* Multiplicative ℤ_[p], Continuous l → ∀ i, l (κ' e (q (a i))) = l (v i) ∧ l (κ' e (q (b i))) = l (w i)) : HasWeightsZeroOneAlong p (fun e => κ e) (r ∘ π) (π ⁻¹' B) := by
  let A : Subgroup E :=
    { carrier := {e | ∀ s, κ e (u (.ofAdd s)) = u (.ofAdd (padicCyclotomicChar (r (π e)) * s))}
      mul_mem' := fun x y s => by simp [x _, y _, mul_assoc]
      one_mem' := fun s => by simp
      inv_mem' := fun {e} x s => (κ e).injective (by rw [x]; simp) }
  have : CompactSpace A := isCompact_iff_compactSpace.1 (IsClosed.isCompact (by
    simp only [A, Subgroup.coe_set_mk, Submonoid.coe_set_mk, Subsemigroup.coe_set_mk, Set.ofPred_forall]
    exact isClosed_iInter fun s => isClosed_eq (ck.comp (Continuous.prodMk_left _)) (cu.comp (continuous_ofAdd.comp ((padicCyclotomicChar_cont.comp (P.cr.comp c)).mul continuous_const)))))
  have dc : ∀ e, ∃ (x : A) (d : Q), e = j d * x := fun e => (tw e).elim fun d h => ⟨⟨(j d)⁻¹ * e, fun s => by simp [h, i2, i3, mul_assoc]⟩, d, by simp⟩
  have cι : Continuous A.subtype := continuous_subtype_val
  have oA : IsOpen ((π.comp A.subtype).range : Set Γ) := by
    convert o using 2
    refine le_antisymm (fun _ ⟨x, h⟩ => ⟨x, h⟩) ?_
    rintro _ ⟨e, rfl⟩; obtain ⟨x, d, rfl⟩ := dc e; exact ⟨x, by simp [i3]⟩
  let ju : Multiplicative ℤ_[p] →* A := (j.comp u).codRestrict _ fun t s => by simp [i2, i3, ← map_mul, ← map_inv]
  have cj' : ∀ (x : A) t, x * ju (.ofAdd t) * x⁻¹ = ju (.ofAdd (padicCyclotomicChar (r (π x)) * t)) := fun x t => Subtype.ext ((i1 _ _).symm.trans (congrArg j (x.2 t)))
  have kk : ∀ e e', κ e = κ e' → κ' e = κ' e' := fun e e' h => MulEquiv.ext (sq.forall.2 fun y => by rw [← kq, h, kq])
  have k2 : ∀ y, κ' (j y) = MulAut.conj (q y) := fun y => MulEquiv.ext (sq.forall.2 fun z => by simp [← kq, i2])
  obtain ⟨E1, _, _, _, _, _, _, s1, k1, r1, a1, a2, a3, a4, a5, a6, a7, a8⟩ := lift_kernel_normal_closed_cyclotomic (κ := κ.comp A.subtype) hp P (ck.comp (cι.prodMap continuous_id)) (c.comp cι) oA
  obtain ⟨E2, _, _, _, _, _, _, s2, k2', r2, b1, b2, b3, b4, b5, b6, b7, b8⟩ := lift_kernel_normal_closed_cyclotomic hp P ck c o
  obtain ⟨E3, _, _, _, _, _, _, s3, k3, r3, c1, c2, c3, c4, c5, c6, c7, c8⟩ := lift_kernel_normal_closed_cyclotomic hp P ck' c o
  have a4 : ∀ e : A, k1 (s1 e) = κ e := a4
  have a5 : ∀ e : A, r1 (s1 e) = r (π e) := a5
  obtain ⟨φ, φ1, φ2⟩ := exists_continuous_lift_of_surjective (f := s2.comp A.subtype) a1 a2 (b1.comp cι) fun e h => b6 _ ((b4 _).trans (by simpa [h] using (a4 e).symm)) ((b5 _).trans (by simpa [h] using (a5 e).symm))
  obtain ⟨ψ, ψ1, ψ2⟩ := exists_continuous_lift_of_surjective (f := s3.comp A.subtype) a1 a2 (c1.comp cι) fun e h => c6 _ ((c4 _).trans ((kk _ 1 (by simpa [h] using (a4 e).symm)).trans (map_one _)))
    ((c5 _).trans (by simpa [h] using (a5 e).symm))
  obtain ⟨j', j1, j2⟩ := exists_continuous_lift_of_surjective (f := s3.comp j) cq sq (c1.comp cj) fun y h => c6 _ (by simp [c4, k2, h]) (by simp [c5, i3])
  have φ2 : ∀ e : A, φ (s1 e) = s2 e := φ2
  have ψ2 : ∀ e : A, ψ (s1 e) = s3 e := ψ2
  have j2 : ∀ y, j' (q y) = s3 (j y) := j2
  have : Nontrivial (Fin g ⊕ Fin g) := ⟨.inl ⟨0, zero_lt_two.trans_le f1.1⟩, .inr ⟨0, zero_lt_two.trans_le f1.1⟩, by simp⟩
  have fr : ∀ (G : Type) [Group G] [Finite G], IsPGroup p G → ∀ α : Fin g ⊕ Fin g → G, ∃! t : Q →* G, IsLocallyConstant t ∧ t ∘ Sum.elim a b = α := fun G _ _ h α => by
    simpa [funext_iff] using f1.2 G h (α ∘ .inl) (α ∘ .inr)
  let X : Fr p :=
    { Q := Q, E := E1, J := Multiplicative ℤ_[p], I := Fin g ⊕ Fin g, z := Sum.elim a b, j := s1.comp ju, κ := k1, G := r1.ker, χ := padicCyclotomicChar.comp r1, odd := hp, pro := hP, fr := fr
      con := ⟨a1.comp ((cj.comp cu).subtype_mk _), a7⟩
      inn := ⟨⟨by rintro _ ⟨t, rfl⟩ x; obtain ⟨x, rfl⟩ := a2 x; exact ⟨_, by simpa using congrArg s1 (cj' x t.toAdd).symm⟩⟩, by rintro _ ⟨t, rfl⟩; exact (a5 _).trans (by simp [ju, i3])⟩
      geo := a8
      sm := a2.forall.2 fun e => a4 e ▸ (sm e).1 }
  let Y : Fr p :=
    { Q := Q, E := E2, J := Q, I := Fin g ⊕ Fin g, z := Sum.elim a b, j := s2.comp j, κ := k2', G := r2.ker, χ := padicCyclotomicChar.comp r2, odd := hp, pro := hP, fr := fr
      con := ⟨b1.comp cj, b7⟩
      inn := ⟨⟨by rintro _ ⟨t, rfl⟩ x; obtain ⟨x, rfl⟩ := b2 x; exact ⟨κ x t, by simp [i1]⟩⟩, by rintro _ ⟨t, rfl⟩; exact (b5 _).trans (by simp [i3])⟩
      geo := b8
      sm := b2.forall.2 fun e => b4 e ▸ (sm e).1 }
  let Z : SurfaceGroupOuterActions.Fr p :=
    { Q := R, E := E3, g := g, a := q ∘ a, b := q ∘ b, j := j', κ := k3, G := r3.ker, χ := padicCyclotomicChar.comp r3, odd := hp, pro := hR, sf := sf
      con := ⟨j1, c7⟩
      inn := c2.forall.2 fun e => sq.forall.2 fun y => by simp [j2, c4, c5, ← kq, i1, k2, i3]
      geo := c8
      h2 := c2.forall.2 fun e l m x y => by simpa [om, c4, c5, kq] using h2 e (l.comp q) (m.comp q) (x.comp cq) (y.comp cq)
      sm := c2.forall.2 fun e => c4 e ▸ (sm e).2
      op := ⟨N, fun v w x y => (hN v w x y).elim fun e m => ⟨s3 e, (c5 e).trans m.1, c4 e ▸ m.2⟩⟩ }
  let M : OnePunctureFrame X :=
    { C := Z, B := Y, e := .refl _, u := u, q := q, ψ := ψ, i := .id Q, f := .refl Q, φ := φ
      con := ⟨cu, cq, ψ1, continuous_id, φ1⟩
      lop := ⟨u1, a2.forall.2 fun e s => by simpa [X, a4, a5] using e.2 s⟩
      cen := fun t : Multiplicative ℤ_[p] => a2.forall.2 fun e m => (show Commute e (ju t) from mul_inv_eq_iff_eq_mul.1 (by simpa [(a5 e).symm.trans m] using cj' e t.toAdd)).symm.map s1
      cap := ⟨Sum.comp_elim q a b, a2.forall.2 fun e y => by simp [X, Z, a4, ψ2, c4, kq], MonoidHom.ext (a2.forall.2 fun e => by simp [X, Z, a5, ψ2, c5]), le_antisymm (sup_le (by
        rintro _ ⟨e, m, rfl⟩; obtain ⟨e, rfl⟩ := a2 e; exact ((congrArg r3 (ψ2 e)).trans ((c5 e).trans (a5 e).symm)).trans m) (by rintro _ ⟨y, rfl⟩; exact (Z.inn 1 y).2.2)) (c2.forall.2 fun e m => by
          obtain ⟨x, d, rfl⟩ := dc e
          exact map_mul s3 _ _ ▸ mul_mem (Subgroup.mem_sup_right ⟨_, j2 d⟩) (Subgroup.mem_sup_left ⟨_, (a5 x).trans (by simpa [i3] using (c5 _).symm.trans m), ψ2 x⟩)),
        top_unique (c2.forall.2 fun e _ => by obtain ⟨x, d, rfl⟩ := dc e; exact map_mul s3 _ _ ▸ mul_mem (Subgroup.mem_sup_right ⟨_, j2 d⟩) (Subgroup.mem_sup_left ⟨_, ψ2 x⟩))⟩
      auxiliaryFullCondition := ⟨⟨continuous_id, Function.surjective_id, b2.forall.2 fun e y => by simp [Y, b4, i1, i2]⟩, a2.forall.2 fun e y => by simp [X, Y, a4, φ2, b4], MonoidHom.ext (a2.forall.2 fun e => by simp [X, Y, a5, φ2, b5]), by
        rintro _ ⟨e, m, rfl⟩; obtain ⟨e, rfl⟩ := a2 e; exact ((congrArg r2 (φ2 e)).trans ((b5 e).trans (a5 e).symm)).trans m,
        top_unique (b2.forall.2 fun e _ => by obtain ⟨x, d, rfl⟩ := dc e; exact map_mul s2 _ _ ▸ mul_mem (Subgroup.mem_sup_right ⟨d, rfl⟩) (Subgroup.mem_sup_left ⟨_, φ2 x⟩))⟩ }
  have := wt p X M Γ E A r B In A.subtype π s1 s2 s3 r1 r2 r3
    ⟨P, a1, c.comp cι, a3, a2, isOpenMap_of_isOpen_range₂ (c.comp cι) oA, a5, fun _ => rfl, le_rfl, a6, fun t => ⟨ju t, rfl, i3 _⟩, fun e m => by
      obtain ⟨d, h⟩ := ine e m
      obtain ⟨t, rfl⟩ := nm d ⟨_, by simpa [h, u1] using (e.2 1).symm⟩
      exact ⟨t, (a4 e).trans (h.trans ((a4 (ju t)).trans (i2 _)).symm)⟩⟩
    ⟨P, b1, c, b3, b2, isOpenMap_of_isOpen_range₂ c o, b5, fun _ => rfl, le_rfl, b6, fun t => ⟨j t, rfl, i3 _⟩, fun e m => (ine e m).imp fun d h => (b4 e).trans (h.trans ((b4 _).trans (i2 _)).symm)⟩
    ⟨P, c1, c, c3, c2, isOpenMap_of_isOpen_range₂ c o, c5, fun _ => rfl, fun _ m => m, c6, sq.forall.2 fun t => ⟨j t, (j2 t).symm, i3 _⟩, fun e m => (ine e m).elim fun d h =>
      ⟨q d, (c4 e).trans ((kk _ _ (h.trans (i2 d).symm)).trans ((c4 _).symm.trans (congrArg k3 (j2 d).symm)))⟩⟩ (MonoidHom.ext φ2) (MonoidHom.ext ψ2)
  simpa only [M, Y, b4] using this
end
theorem weightLifting_of_CP_WT : LoopAndCapProperties → WeightsFromThreeFrames → PuncturedWeightsAtPoint := by
  intro cp wt p _ Q _ _ _ _ _ _ g a b u hp hP f1 cu u1 Γ E _ _ _ _ _ _ _ _ _ r B In j π κ N P cj ij cπ sπ kπ i1 ine tw hN
  obtain ⟨-, ur, nm, ac, R, _, _, _, _, _, _, q, cq, sq, kq, ix, sf, lf, ex⟩ := cp p Q g a b u hp hP f1 cu u1
  have hR : ProP p R := fun U o _ => ix ⟨U, o⟩
  have ck : Continuous fun x : E × Q => κ x.1 x.2 := (cj.isClosedEmbedding ij).isInducing.continuous_iff.2 (by simp only [Function.comp_def, i1]; fun_prop)
  have i2 : ∀ q, κ (j q) = MulAut.conj q := fun q => MulEquiv.ext fun x => ij (by simp [i1])
  obtain ⟨κ', ck', kk⟩ := ex E κ ck fun e => (tw e).elim fun d h => by
    rw [h]; exact q.normal_ker.conj_mem _ (kq.ge ((ur.le.trans (Subgroup.topologicalClosure_mono (Subgroup.zpowers_le.2 (Subgroup.subset_normalClosure (Set.mem_singleton (rel a b)))))) ⟨_, rfl⟩)) d
  have o := isOpen_trivialModPSubgroup hR sf ck'
  have : CompactSpace (trivialModPSubgroup p κ') := isCompact_iff_compactSpace.1 (Subgroup.isClosed_of_isOpen _ o).isCompact
  have pd : (p : ℤ_[p]) ∣ p ^ (N + 1) := dvd_pow_self _ N.succ_ne_zero
  have ac := fun e => (tw e).imp fun d h => ac (κ e).toMonoidHom d _ (ck.comp (Continuous.prodMk_right e)) h
  have A := Wg_comp_preimage (E := trivialModPSubgroup p κ') (j := j.codRestrict _ fun y l _ => sq.forall.2 fun z => by simp [← kk, i2]) (κ := κ.comp (Subgroup.subtype _)) (κ' := κ'.comp (Subgroup.subtype _))
    (π := π.comp (Subgroup.subtype _)) wt hp hP hR f1 sf cu u1 nm cq sq P (cj.subtype_mk _) (ck.comp (continuous_subtype_val.prodMap continuous_id)) (ck'.comp (continuous_subtype_val.prodMap continuous_id))
    (fun e => kk e) (cπ.comp continuous_subtype_val) ((isOpenMap_of_isOpen_range₂ cπ (by simp [sπ.range_eq])).comp o.isOpenMap_subtype_val).isOpen_range (fun e q => Subtype.ext (i1 e q)) i2 (fun q => kπ.ge ⟨q, rfl⟩)
    (fun e => ine e) (fun e => (ac e).imp fun _ h => h.1) (fun e => (ac e).elim fun _ h => h.2)
    (fun e => ⟨fun l k y => by obtain ⟨l, t, rfl⟩ := lf l k; simpa [kk] using e.2 l t (q y), e.2⟩) (N + 1) fun v w x y => by
      obtain ⟨v, rfl⟩ := sq.comp_left v
      obtain ⟨w, rfl⟩ := sq.comp_left w
      obtain ⟨e, e1, e3⟩ := hN v w (fun l m k k' => by obtain ⟨l, t, rfl⟩ := lf l k; obtain ⟨m, t', rfl⟩ := lf m k'; exact x l m t t') fun l k i => by
        obtain ⟨l, t, rfl⟩ := lf l k
        simpa using (y l t i).imp (pow_dvd_pow _ N.le_succ).trans (pow_dvd_pow _ N.le_succ).trans
      have e3 := fun (l : R →* _) (k : Continuous l) => e3 (l.comp q) (k.comp cq)
      simp only [MonoidHom.comp_apply, kk] at e3
      refine ⟨⟨e, mem_trivialModPSubgroup_of_generators hR sf ck' fun l k i => ?_⟩, e1, e3⟩
      rcases i with i | i
      · simpa [(e3 l k i).1] using pd.trans (y l k i).1
      · simpa [(e3 l k i).2] using pd.trans (y l k i).2
  refine fun O f cf => Submodule.span_mono ?_ (A O f cf)
  rintro ψ ⟨x, y, m, w, z⟩
  refine ⟨x, y, m, w, ?_⟩
  filter_upwards [o.isOpenMap_subtype_val.image_mem_nhds z]
  rintro _ ⟨e, t, rfl⟩; exact t
end ProPGrothendieck.SurfaceGroupOuterActions.K
