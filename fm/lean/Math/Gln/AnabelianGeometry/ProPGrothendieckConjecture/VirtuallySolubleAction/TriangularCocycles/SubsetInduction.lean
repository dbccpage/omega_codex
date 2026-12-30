import Gln.AnabelianGeometry.ProPGrothendieckConjecture.VirtuallySolubleAction.TriangularCocycles.FactorSections

noncomputable section
namespace ProPGrothendieck.VirtuallySolubleAction
open ProPGrothendieck.IR Matrix Submodule Module Filter
open scoped Classical
variable {p : ℕ} [Fact p.Prime]
theorem exists_equiv_dm2_mt_eq_submatrix {U I : Type} {χ g : I → U → ℂ_[p]} {i m} {S : Finset I} (a : m ∈ S) (n : m ≠ i) (h : ∀ x, χ m x = 1) : ∃ η : Finset.Icc {i} (S.erase m) ⊕ Finset.Icc {i} (S.erase m) ≃ Finset.Icc {i} S, (∀ J, (η (.inl J)).1 = J) ∧
    ∀ x, dm2 (mt χ g _) (g m) x = (mt χ g _ x).submatrix η η := by
  have q : ∀ J : Finset.Icc {i} (S.erase m), m ∉ J.1 := fun J u => by simpa using (Finset.mem_Icc.1 J.2).2 u
  refine ⟨⟨Sum.elim (fun J => ⟨J, Finset.Icc_subset_Icc_right (S.erase_subset m) J.2⟩) fun J => ⟨insert m J, Finset.mem_Icc.2 ⟨(Finset.mem_Icc.1 J.2).1.trans (Finset.subset_insert ..), Finset.insert_subset a ((Finset.mem_Icc.1 J.2).2.trans (S.erase_subset m))⟩⟩,
    fun T => (if m ∈ T.1 then Sum.inr else Sum.inl) ⟨T.1.erase m, Finset.mem_Icc.2 ⟨Finset.subset_erase.2 ⟨(Finset.mem_Icc.1 T.2).1, by simpa⟩, Finset.erase_subset_erase m (Finset.mem_Icc.1 T.2).2⟩⟩, by rintro (J | J) <;> simp [q J],
    fun T => by dsimp only; split_ifs with u <;> simp [u]⟩, fun _ => rfl, fun x => ?_⟩
  ext (T | T) (J | J) <;> simp [dm2, mt, Finset.insert_subset_iff, q, Finset.subset_insert_iff_of_notMem (q J), Finset.insert_sdiff_of_notMem _ (q J), Finset.sdiff_insert_of_notMem (q T), h, mul_left_comm]
theorem eta_mv {U S T : Type} [Fintype S] [Fintype T] (η : S ≃ T) {ρ : U → Matrix S S ℂ_[p]} {σ : U → Matrix T T ℂ_[p]} (h : ∀ x, ρ x = (σ x).submatrix η η) (x a) :
    LinearMap.funLeft ℂ_[p] ℂ_[p] η.symm (ρ x *ᵥ a) = σ x *ᵥ LinearMap.funLeft ℂ_[p] ℂ_[p] η.symm a := funext fun t => by
  rw [h, submatrix_mulVec_equiv]; exact congrArg (σ x *ᵥ a ∘ η.symm) (η.apply_symm_apply t)
section
variable {U O S : Type} [Group U] [TopologicalSpace U] [Group O] [TopologicalSpace O] [Fintype S] {r : S → ℕ} {o : S} {N N' : Set (U → U)} {ρ : U → Matrix S S ℂ_[p]} {Y : Submodule ℂ_[p] (U → ℂ_[p])} {ψ : Pt p U}
theorem exists_finiteOrder_coordinate_eq_comp {I : Type} (j : O →* U) (c : Continuous j) (Ψ : ContinuousCharacterPoint p (I → U)) (t : Ψ.1 ∈ FiniteOrderCharacters₂ p _) : ∃ Φ : ContinuousCharacterPoint p (I → O), Φ.1 ∈ FiniteOrderCharacters₂ p _ ∧ ∀ l, co Φ.1 l = (co Ψ.1 l).comp j :=
  have d : Continuous (j.compLeft I) := continuous_pi fun i => c.comp (continuous_apply i)
  ⟨⟨Ψ.1.comp (j.compLeft I), Ψ.2.comp d⟩, t.comp_continuous d, fun l => MonoidHom.ext fun y => congrArg Ψ.1 (funext (Pi.apply_mulSingle (fun _ => j) (fun _ => j.map_one) l y))⟩
variable (t : Tri r ρ) (z : r o = 0) (d : ∀ x, ρ x o o = ψ x)
include t z d
omit [TopologicalSpace U] in
theorem tri_r (x) : ρ x o = Pi.single o (ψ x) := funext fun J => (eq_or_ne J o).elim (by rintro rfl; simp [d]) fun n => by simp [n, t x o J n (by omega)]
theorem le_coboundaries_sup_span_comp_sub {M} (m : IsInvariantSectionGraph ρ N o Y M) (l : N' ⊆ N) (y : yk N' ψ Y = Y) : M ≤ MatrixCoboundaries₂ ρ ⊔ span _ {d | ∃ k ∈ N', ∃ c ∈ MatrixCocycles₃ ρ, d = c ∘ k - c} := fun b u => by
  obtain ⟨v, ⟨a, w⟩, e⟩ := (sup_le (c := (M ⊓ (MatrixCoboundaries₂ ρ ⊔ span _ {d | ∃ k ∈ N', ∃ c ∈ MatrixCocycles₃ ρ, d = c ∘ k - c})).map (bt _ U o)) (fun c u => ((mem_coboundaries_iff_entry_matrixCoboundary t z d).1 u).imp fun v w => ⟨⟨m.1 w.1, mem_sup_left w.1⟩, w.2⟩) (span_le.2 (by
    rintro _ ⟨k, u, c, v, rfl⟩; rw [m.2.2.1] at v; obtain ⟨b, v, rfl⟩ := v; exact ⟨_, ⟨sub_mem ((m.2.2.2 b v).2 k (l u)) v, mem_sup_right (subset_span ⟨k, u, b, m.2.1 v, rfl⟩)⟩, rfl⟩))) (y.ge ((m.2.2.1 _).2 ⟨b, u, rfl⟩))
  exact (sub_mem_iff_left _ w).1 (mem_sup_left ((m.2.2.2 _ (sub_mem u a)).1 (sub_eq_zero.2 e.symm)))
theorem isInvariantSectionGraph_of_subsingleton (s : ∀ T, T = o) (a : TwistedCoboundaries ψ ≤ Y ∧ Y ≤ ContinuousTwistedCocycles ψ) (k : ∀ k ∈ N, ∀ c ∈ Y, c ∘ k ∈ Y) : IsInvariantSectionGraph ρ N o Y (Y.comap (bt _ U o)) :=
  ⟨fun b m => a.1 ((mem_coboundaries_iff_entry_matrixCoboundary t z d).2 ⟨b, m, rfl⟩), fun b m => mem_matrixCocycles_iff.2 ⟨continuous_pi fun T => s T ▸ (mem_continuousTwistedCocycles_iff₂.1 (a.2 m)).1, fun x y => funext fun T => by rw [s T, Pi.add_apply, tri_mv t (by omega), d]; exact (mem_continuousTwistedCocycles_iff₂.1 (a.2 m)).2 x y⟩,
    fun c => ⟨fun m => ⟨fun x _ => c x, m, rfl⟩, fun ⟨_, m, e⟩ => e ▸ m⟩, fun b m => ⟨fun e => (funext₂ fun x T => s T ▸ congrFun e x : b = 0) ▸ zero_mem _, fun l u => k l u _ m⟩⟩
end
theorem empty_notMem_Icc_singleton {I : Type} {i : I} {S : Finset I} : ∅ ∉ Finset.Icc {i} S := by simp
theorem IsFactorSections.rp {L : LayerData p} {I : Type} {g : I → _} (G : IsFactorSections L g) (Ψ) {D} (h : ∀ J ∈ D, ∀ T ∈ D, Finset.Icc J T ⊆ D) : IsContinuousMatrixAction (mt (co Ψ.1 ·) (vl Ψ ∘ g ·) D) := Rp_mt_of_cocycles (co_c Ψ) (fun i => (sat_b L.gn.2.1 (co_c Ψ i)).2 (G i Ψ).1) h
theorem Icc_subset_Icc_of_mem_Icc {I : Type} {A S : Finset I} : ∀ J ∈ Finset.Icc A S, ∀ T ∈ Finset.Icc A S, Finset.Icc J T ⊆ Finset.Icc A S := fun _ a _ b => Finset.Icc_subset_Icc (Finset.mem_Icc.1 a).1 (Finset.mem_Icc.1 b).2
theorem IsFactorSections.jt (jd : DerivativesAtPoint) {L : LayerData p} {I : Type} [Fintype I] {g : I → _} (G : IsFactorSections L g) (Ψ i S) {ξ} (z : ξ ∈ ContinuousTwistedCocycles (1 : Pt p L.U)) :
    ∃ e, IsJetAt vl Ψ e ∧ ∀ x T J, (e (mt (th p L.U ·) g (Finset.Icc {i} S) x T J)).snd = ξ x * vl Ψ (mt (th p L.U ·) g _ x T J) := by
  obtain ⟨z, z'⟩ := mem_continuousTwistedCocycles_iff₂.1 z
  obtain ⟨e, Q, t, a, b⟩ := jd p _ (L.pk.2.2 I).1 Ψ (fun v => ξ (v i)) (mem_continuousTwistedCocycles_iff₂.2 ⟨z.comp (continuous_apply i), fun u v => z' _ _⟩)
  have o : ∀ l ≠ i, ∀ y, ξ (Pi.mulSingle (M := fun _ => L.U) l y i) = 0 := fun l n y => by simpa [Pi.mulSingle_eq_of_ne' n] using z' 1 1
  have q : ∀ (K : Finset I) (f : I → _), (∀ l ∈ K, (e (f l)).snd = 0) → (e (∏ l ∈ K, f l)).snd = 0 := fun K f => K.prod_induction f (fun a => (e a).snd = 0) (fun a b u v => by simp [u, v]) (by simp)
  refine ⟨e, ⟨Q, t, a⟩, fun x T J => ?_⟩
  have m : i ∈ J.1 := (Finset.mem_Icc.1 J.2).1 (by simp)
  rw [mt, of_apply]; split_ifs
  swap; · simp
  rw [← Finset.mul_prod_erase _ _ m, map_mul e, map_mul e, DualNumber.snd_mul, DualNumber.snd_mul, q _ (th p L.U · x) fun l u => ((b _).1.trans (congrArg _ (o l (Finset.ne_of_mem_erase u) x))).trans (mul_zero _),
    q _ (g · x) fun l u => tendsto_nhds_unique (a _).2 (tendsto_const_nhds.congr fun n => (mul_eq_zero_of_right _ (sub_eq_zero.2 (congrFun ((G l Ψ).2 _ (MonoidHom.ext fun y => (b _).2 (o l (fun e => (Finset.mem_sdiff.1 u).2 (e ▸ m)) y) n)) x))).symm),
    show (e (th p L.U i x)).snd = vl Ψ (th p L.U i x) * ξ x from (b _).1.trans (congrArg (_ * ξ ·) (Pi.mulSingle_eq_same (M := fun _ => L.U) i x)), (a _).1, (a _).1, (a _).1, map_mul, map_mul]
  ring
set_option maxHeartbeats 1000000 in
theorem xa_all (si : ProductSliceStatement) (av : AV') (cr : CocycleTransferStatement) (jd : DerivativesAtPoint) (ba : LimitCocycleContinuous) {C : Set (LayerData p)} (cl : ∀ L ∈ C, ∀ ψ ∈ FiniteOrderCharacters₂ p L.U, ∃ L' ∈ C, Cv L L' ψ) {I : Type} [Fintype I] (i : I) (S : Finset I) :
    ∀ L ∈ C, ∀ g, IsFactorSections L g → ∀ o : {i} ∈ Finset.Icc {i} S, ∃ M, FractionFieldSection (mt (th p L.U ·) g _) L.N ⟨_, o⟩ (FamilySectionsAlong (th p L.U i) L.Y) M := by
  induction S using Finset.strongInduction with
  | H S ih =>
    intro L c g G o
    have d := fun (Ψ : ContinuousCharacterPoint p (I → L.U)) x => (mt_diagonal (χ := co Ψ.1) (g := (vl Ψ ∘ g ·)) x ⟨_, o⟩).trans (DFunLike.congr_fun (Finset.prod_singleton ..) x)
    by_cases h : S ⊆ {i}
    · exact (exists_point_of_holdsOffThinSubset (G.a o).1).elim fun ψ ⟨_, a, b⟩ => b ⟨ψ, a⟩ rfl ⟨_, isInvariantSectionGraph_of_subsingleton (mt_triangular empty_notMem_Icc_singleton) rfl (d _) (fun T => Subtype.ext (((Finset.mem_Icc.1 T.2).2.trans h).antisymm (Finset.mem_Icc.1 T.2).1)) (sat_b L.gn.1 (co_c _ i)) fun k => L.yk (co_c _ i)⟩
    obtain ⟨m, ms, mi⟩ := Finset.not_subset.1 h
    replace mi : m ≠ i := by simpa using mi
    have s0 := (si p _ L.pk.1 I ∅ 1 .univ (.const 1) (by simp)).2
    obtain ⟨P, p1, p2⟩ := L.two si (Th_and_of_isDomain (Th_and_of_isDomain (G.a o).1 G.ne) (Th_and_of_isDomain ((s0 m (by simp)).2 {i} _ (Finset.ne_empty_of_mem (a := i) (by simp [mi.symm])) (Finset.ne_empty_of_mem (a := i) (by simp [mi.symm])) L.gn.2.2.2.2.2.2) ((s0 i (by simp)).2 {i, m} _ (Finset.ne_empty_of_mem (a := m) (by simp [mi])) (Finset.ne_empty_of_mem (a := m) (by simp [mi])) L.gn.2.2.2.1.2)))
    clear s0
    obtain ⟨L', c', j, N, n1, je, j1, ng, n2, n3, n4⟩ := cl L c (co P.1 m) (p1.comp_continuous (continuous_mulSingle (A := fun _ => L.U) m))
    obtain ⟨⟨F, _, f1, f2⟩, f3⟩ := si p _ L.pk.1 I {m} P.1 _ p1 rfl
    obtain ⟨Ψ, ⟨⟨t, e⟩, ⟨ge, ne⟩, x1, nh⟩, cv, ok, nn⟩ := ((f1.and (f2 _ (p2 _ rfl))).and ((eventually_all.2 fun l : {l // m ≠ l} => f2 _ ((f3 l (by simpa using l.2)).1 _ n4)).and ((f2 _ ((f3 i (by simpa)).1 _ ng.1)).and
      (eventually_all.2 fun T : {T : Finset I // T.erase i ≠ ∅ ∧ T.erase i ≠ Finset.erase {m} i} => f2 _ ((f3 i (by simpa)).2 T _ T.2.1 T.2.2 ng.2))))).exists
    simp only [MonoidHom.coprod_comp_inl, MonoidHom.coprod_comp_inr, Finset.prod_singleton, Finset.prod_pair mi.symm, Set.mem_ofPred_eq] at e x1 nh nn
    rw [← e] at j1 cv
    replace j1 : ∀ y, co Ψ.1 m (j y) = 1 := DFunLike.congr_fun j1
    obtain ⟨Φ, t', u⟩ := exists_finiteOrder_coordinate_eq_comp j je.continuous Ψ t
    obtain ⟨g', G', v⟩ := exists_Gs_value_comp_eq L' av Φ t' (fun l => if l = m then 0 else (vl Ψ ∘ g l) ∘ j) fun l => by
      split_ifs with w
      exacts [⟨zero_mem _, fun _ => ⟨0, map_zero _⟩⟩, ⟨u l ▸ (cv ⟨l, Ne.symm w⟩).2.2.2 _ (G l Ψ).1, fun _ => (av p _ (L.pk.2.2 I).1 Ψ t).1 _⟩]
    have o' : {i} ∈ Finset.Icc {i} (S.erase m) := by simpa [mi.symm] using o
    obtain ⟨M, w⟩ := ih _ (Finset.erase_ssubset ms) L' c' g' G' o'
    have z := mem_continuousTwistedCocycles_iff₂.1 ((sat_b L.gn.2.1 (co_c Ψ m)).2 (G m Ψ).1)
    replace z : (vl Ψ ∘ g m) ∘ j ∈ ContinuousTwistedCocycles (1 : Pt p L'.U) := mem_continuousTwistedCocycles_iff₂.2 ⟨z.1.comp je.continuous, fun a b => by simp only [Function.comp_apply (g := j), map_mul, z.2, j1]; rfl⟩
    obtain ⟨ε, e1, e2⟩ := G'.jt jd Φ i (S.erase m) z
    obtain ⟨M₁, x1⟩ := x1 _ _ rfl rfl _ (G m Ψ).1
    obtain ⟨σ, hσ⟩ : ∃ σ, σ = fun x => !![co Ψ.1 i x, 0; co Ψ.1 i x * (vl Ψ ∘ g m) x, co Ψ.1 i x * co Ψ.1 m x] := ⟨_, rfl⟩
    rw [← hσ] at x1
    have ts : Tri Fin.val σ := fun x T J => by fin_cases T <;> fin_cases J <;> simp [hσ]
    have ds : ∀ x, σ x 0 0 = co Ψ.1 i x := fun x => by rw [hσ]; rfl
    obtain ⟨K, k1, k2, k3⟩ := ((G'.a o').2 M w Φ t' (u i ▸ (cv ⟨i, mi⟩).2.1)).2.2 e1 e2 z ba (σ ∘ j) fun y => by rw [hσ, u]; simp only [Function.comp_apply (g := j), j1, mul_one]; rfl
    rw [mt_congr₂ (χ := (co Φ.1 ·)) (D := .Icc {i} (S.erase m)) (χ' := fun l => co Ψ.1 l ∘ j) (g' := fun l => (vl Ψ ∘ g l) ∘ j) fun T a => ⟨fun l _ => congrArg DFunLike.coe (u l), fun _ _ l b => (v l).trans (if_neg (Finset.ne_of_mem_erase ((Finset.mem_Icc.1 a).2 (Finset.mem_sdiff.1 b).1)))⟩] at k1 k2
    obtain ⟨η, h1, h2⟩ := exists_equiv_dm2_mt_eq_submatrix (χ := fun l => co Ψ.1 l ∘ j) (g := fun l => (vl Ψ ∘ g l) ∘ j) ms mi j1
    replace h1 : η.symm ⟨_, o⟩ = .inl ⟨_, o'⟩ := η.symm_apply_eq.2 (Subtype.ext (h1 ⟨_, o'⟩).symm)
    have rp := G.rp Ψ (Icc_subset_Icc_of_mem_Icc (A := {i}) (S := S))
    have sb := sat_b L.gn.1 (co_c Ψ i)
    have rk := fun k a => (G.k (.Icc {i} S) (k := k) a).2 Ψ
    have gn := L.gn.2.2.2.2.1
    obtain ⟨-, τ, t1, t2⟩ := cr p _ _ _ j _ je rp.1 rp.2.1 rp.2.2
    have := j.range.quotient_finite_of_isOpen je.isOpen_range
    have := j.range.finiteIndex_of_finite_quotient
    have h3 := eta_mv η (σ := mt (co Ψ.1 ·) (vl Ψ ∘ g ·) (.Icc {i} S) ∘ j) h2
    refine ge Ψ rfl ⟨_, isInvariantSectionGraph_of_normal (θ := fun T => ∏ l ∈ T.1, co Ψ.1 l) (mt_triangular empty_notMem_Icc_singleton) mt_diagonal (fun T => ne T fun e => empty_notMem_Icc_singleton (e ▸ T.2)) (fun T a => ?_) rfl n1 (fun k a => ⟨rk k a, L.zk a (rk k a), L.yk (co_c Ψ i) a,
      (gn k a).2.1.elim fun κ b => ⟨_, b.2, b.1 ▸ ⟨κ.self_comp_symm, κ.symm_comp_self⟩⟩, n2 k a⟩) (transfer_coboundaries_and_Ms rp (mt_triangular empty_notMem_Icc_singleton) rfl (d Ψ) sb.1 t1 ((K ⊓ (M₁.map (.funLeft _ _ j)).comap ((LinearMap.funLeft _ _ ![.inl ⟨_, o'⟩, .inr ⟨_, o'⟩]).compLeft _)).map
        ((LinearMap.funLeft _ _ η.symm).compLeft _)) ?_ (fun y a => ?_) ?_ fun k a => rk k (n1 a)).2⟩
    · have b : i ∈ T.1 := (Finset.mem_Icc.1 T.2).1 (by simp)
      simp only [Finset.prod_singleton]
      by_cases q : T.1.erase i = Finset.erase {m} i
      · rw [← Finset.mul_prod_erase _ _ b, q, Finset.erase_eq_of_notMem (by simp [mi.symm]), Finset.prod_singleton]
        exact cocycleTransfer_le nh (cv ⟨i, mi⟩).1 sb.1 sb.2 ((sat_b L.gn.1 ((co_c Ψ i).mul (co_c Ψ m))).elim le_trans) fun k a => ⟨((gn k a).2.2 _ (co_c Ψ i)).1, ((gn k a).2.2 _ ((co_c Ψ i).mul (co_c Ψ m))).1⟩
      exact nn ⟨T, fun e => a (Subtype.ext (by rw [← Finset.insert_erase b, e]; rfl)), q⟩
    · rintro _ ⟨b, a, rfl⟩ y s
      exact (t2 _ (linearMap_comp_mem_matrixCocycles _ h3 (k1 a.1))).2.2 _ _ y (sb.2 s) (tri_r (mt_triangular empty_notMem_Icc_singleton) rfl (d Ψ))
    · rw [x1.2.2.1] at a
      obtain ⟨b, a, rfl⟩ := a
      obtain ⟨β, s, q⟩ := k3 (b ∘ j) ((sup_le (c := comap (.funLeft ℂ_[p] _ j) (MatrixCoboundaries₂ (σ ∘ j) ⊔ span _ {d | ∃ k ∈ L'.N, ∃ c ∈ MatrixCocycles₃ (σ ∘ j), d = c ∘ k - c})) (fun b a => mem_sup_left (precomp_mem_matrixCoboundaries j a)) (span_le.2 (by
        rintro _ ⟨k, a, b, s, rfl⟩; exact (n3 k a).1.elim fun k' q => mem_sup_right (subset_span ⟨k', q.1, _, comp_hom_mem_matrixCocycles j je.continuous s, congrArg (b ∘ · - b ∘ j) q.2.symm⟩)))) (le_coboundaries_sup_span_comp_sub ts rfl ds x1 n1 ok.2.1 a))
      exact ⟨_, ⟨β, ⟨s, b, a, q.symm⟩, rfl⟩, funext fun y => (congrArg (β y) h1).trans (congrFun₂ q y 0)⟩
    rintro _ ⟨β, ⟨s, b, a, q⟩, rfl⟩
    have y := t2 _ (linearMap_comp_mem_matrixCocycles _ h3 (k1 s))
    refine ⟨y.1, ⟨_, (x1.2.2.1 _).2 ⟨b, a, rfl⟩, funext fun y => (congrArg (β y) h1).trans (congrFun₂ q y 0).symm, fun e => linearMap_comp_mem_matrixCoboundaries _ h3 ((k2 β s).2 ((show b ∘ j = _ from q) ▸ precomp_mem_matrixCoboundaries j (mem_matrixCoboundaries_of_entry_mem ts rfl ds x1.1 (fun b u => (x1.2.2.2 b u).1) a e) :))⟩, fun k e => ?_⟩
    obtain ⟨k', e', f⟩ := (n3 k e).1
    obtain ⟨f', ⟨κ, rfl, -⟩, -⟩ := gn k (n1 e)
    exact ⟨_, ⟨β ∘ k', ⟨(k2 β s).1 k' e', b ∘ κ, (x1.2.2.2 b a).2 _ (n1 e), (congrArg (b ∘ ·) f.symm).trans (congrArg (· ∘ k') q)⟩, rfl⟩, y.2.1 κ k' f' f (rk _ (n1 e))⟩
end ProPGrothendieck.VirtuallySolubleAction
