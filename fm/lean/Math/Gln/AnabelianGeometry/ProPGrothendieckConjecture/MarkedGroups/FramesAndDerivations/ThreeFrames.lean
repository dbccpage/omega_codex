import Gln.AnabelianGeometry.ProPGrothendieckConjecture.MarkedGroups.CoreDefs
import Gln.AnabelianGeometry.ProPGrothendieckConjecture.SurfaceGroupActions.OnePuncture.Assembly.Main

noncomputable section
namespace ProPGrothendieck.SurfaceGroupOuterActions.K.Y
open AbsoluteGrothendieck AbsoluteGrothendieck.SecondMomentDistributions Filter Topology Matrix
theorem l1_sd {Q E : Type} [Group Q] [TopologicalSpace Q] [IsTopologicalGroup Q] [CompactSpace Q] [T2Space Q] [TotallyDisconnectedSpace Q]
    [Group E] [TopologicalSpace E] [IsTopologicalGroup E] [CompactSpace E] [T2Space E] [TotallyDisconnectedSpace E] (κ : E →* MulAut Q) (c : Continuous fun x : E × Q => κ x.1 x.2) :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S) (_ : CompactSpace S) (_ : T2Space S) (_ : TotallyDisconnectedSpace S)
      (j : Q →* S) (φ : E →* S) (π : S →* E) (k : S →* MulAut Q), Continuous j ∧ Continuous φ ∧ Continuous π ∧ (Continuous fun x : S × Q => k x.1 x.2) ∧
      (∀ e, π (φ e) = e ∧ k (φ e) = κ e) ∧ (∀ q, π (j q) = 1 ∧ k (j q) = MulAut.conj q) ∧ (∀ s, ∃ q, ∀ y, k s y = q * κ (π s) y * q⁻¹) ∧ (∀ s q, j (k s q) = s * j q * s⁻¹) ∧
      ∀ G : Subgroup E, G.map φ ⊔ j.range = G.comap π := by
  let S := Q ⋊[κ] E
  let t : S ≃ Q × E := SemidirectProduct.equivProd
  let _ : TopologicalSpace S := .induced t inferInstance
  let h : S ≃ₜ Q × E := t.toHomeomorphOfIsInducing ⟨rfl⟩
  have l : Continuous fun s : S => s.left := continuous_fst.comp h.continuous
  have r : Continuous fun s : S => s.right := continuous_snd.comp h.continuous
  have : ContinuousMul S := ⟨continuous_induced_rng.2 (((l.comp continuous_fst).mul (c.comp ((r.comp continuous_fst).prodMk (l.comp continuous_snd)))).prodMk
    ((r.comp continuous_fst).mul (r.comp continuous_snd)))⟩
  have : ContinuousInv S := ⟨continuous_induced_rng.2 ((c.comp (r.inv.prodMk l.inv)).prodMk r.inv)⟩
  let k : S →* MulAut Q := SemidirectProduct.lift MulAut.conj κ fun e => by ext q y; simp
  refine ⟨S, inferInstance, inferInstance, {}, h.symm.compactSpace, h.symm.t2Space, h.symm.totallyDisconnectedSpace, SemidirectProduct.inl, SemidirectProduct.inr, SemidirectProduct.rightHom, k,
    continuous_induced_rng.2 (continuous_id.prodMk continuous_const), continuous_induced_rng.2 (continuous_const.prodMk continuous_id), r,
    ((l.comp continuous_fst).mul (c.comp (r.prodMap continuous_id))).mul (l.comp continuous_fst).inv, fun e => ⟨rfl, SemidirectProduct.lift_inr ..⟩, fun e => ⟨rfl, SemidirectProduct.lift_inl ..⟩,
    fun s => ⟨s.left, fun _ => rfl⟩, fun s q => ?_, fun G => le_antisymm (sup_le ?_ ?_) fun s m => ?_⟩
  · change SemidirectProduct.inl (s.left * κ s.right q * s.left⁻¹) = _
    ext <;> simp [S]
  · rintro _ ⟨e, m, rfl⟩; exact m
  · rintro _ ⟨e, rfl⟩; exact G.one_mem
  · rw [← SemidirectProduct.inl_left_mul_inr_right s]
    exact mul_mem (Subgroup.mem_sup_right ⟨_, rfl⟩) (Subgroup.mem_sup_left ⟨_, m, rfl⟩)
variable {p : ℕ} [Fact p.Prime]
theorem l1_geo (X : Fr p) {S : Type} [Group S] [TopologicalSpace S] {φ : X.E →* S} {π : S →* X.E} (c : Continuous π) (h : ∀ e, π (φ e) = e) :
    (X.G.comap π).Normal ∧ IsClosed (X.G.comap π : Set S) ∧ X.G.comap π ≤ (X.χ.comp π).ker ∧ Infinite (X.χ.comp π).range :=
  ⟨X.geo.1.comap _, X.geo.2.1.preimage c, fun _ m => X.geo.2.2.1 m, by
    rw [MonoidHom.range_comp, MonoidHom.range_eq_top.2 fun e => ⟨_, h e⟩, ← MonoidHom.range_eq_map]; exact X.geo.2.2.2⟩
theorem l1_B (X : Fr p) : ∃ (B : Fr p) (i : B.Q →* B.J) (f : X.Q ≃* B.Q) (φ : X.E →* B.E), Continuous f ∧ Continuous φ ∧
    (IsFibreMap B i ∧ (∀ a y, f (X.κ a y) = B.κ (φ a) (f y)) ∧ B.χ.comp φ = X.χ ∧ X.G.map φ ≤ B.G ∧ φ.range ⊔ B.j.range = ⊤) ∧
    ∀ u : Multiplicative ℤ_[p] → X.Q, Go' (Set.range (f ∘ u)) → Go' (Set.range u) := by
  obtain ⟨S, _, _, _, _, _, _, j, φ, π, k, cj, cφ, cπ, ck, a, b, c, d, e⟩ := l1_sd X.κ X.con.2.2
  let B : Fr p :=
    { Q := X.Q, E := S, J := X.Q, I := X.I, z := X.z, j := j, κ := k, G := X.G.comap π, χ := X.χ.comp π, odd := X.odd, pro := X.pro, fr := X.fr
      con := ⟨cj, X.con.2.1.comp cπ, ck⟩
      inn := ⟨⟨by rintro _ ⟨q, rfl⟩ s; exact ⟨_, d s q⟩⟩, (le_sup_right (a := X.G.map φ)).trans (e X.G).le⟩
      geo := l1_geo X cπ fun e => (a e).1
      sm := fun s l cl y => by
        obtain ⟨q, h⟩ := c s
        simpa [h] using X.sm (π s) l cl y }
  refine ⟨B, .id _, .refl _, φ, continuous_id, cφ, ⟨⟨continuous_id, Function.surjective_id, fun s q => ⟨d s q, (b q).2⟩⟩, fun s y => (DFunLike.congr_fun (a s).2 y).symm,
    MonoidHom.ext fun s => congrArg X.χ (a s).1, fun _ m => (e X.G).le (Subgroup.mem_sup_left m), by rw [MonoidHom.range_eq_map]; exact e ⊤⟩, fun u g O y o n => (g O y o n).imp fun m ⟨v, f, s, t⟩ =>
      ⟨fun i => ⟨π (v i).1, (v i).2⟩, f, s, ?_⟩⟩
  refine fun z => t ((congrArg det (Matrix.ext fun i l => Eq.symm ?_)).trans z)
  refine congrArg (limUnder (atTop : Filter ℕ)) (funext fun m => ?_)
  obtain ⟨q, h⟩ := c ((v i).1 ^ p ^ m)
  change _ = _ * (f l (k _ y) - _)
  rw [h, (s l).2, inv_mul_cancel_left, map_pow π]
theorem punctureLoopGood_holds : K.PunctureLoopGood := by
  obtain ⟨-, -, -, -, c5, ld, gd, -, -, lf, gv, g0, go⟩ := onePuncture_implications_conjunction
  have ld := ld unipotent_an_holds unipotent_rp_holds onePuncture_loopLeadingTerm_holds
  exact go unipotent_rp_holds (gd unipotent_rp_holds onePunctureFamily_C4 (c5 onePuncture_loopLeadingTerm_holds onePuncture_weightFiltration_holds) ld.1 ld.2) (GK_of_AN_LI_RP_K0_DC unipotent_an_holds unipotent_li_holds unipotent_rp_holds unipotent_k0_holds unipotent_dc_holds) (lf unipotent_rp_holds).1 (gv genusZero_GW_holds) (g0 unipotent_an_holds)
variable {X : Fr p} {g : ℕ}
theorem l1_F1 (e : HandleIndex g ≃ X.I) (h : 2 ≤ g) : SurfaceActionLimitTower.F1 p (X.z ∘ e ∘ .inl) (X.z ∘ e ∘ .inr) := ⟨h, fun P _ _ i α β => by
  refine (existsUnique_congr fun t => and_congr_right fun _ => ?_).1 (X.fr P i (Sum.elim α β ∘ e.symm))
  rw [Equiv.eq_comp_symm]
  exact ⟨fun k => ⟨congrArg (· ∘ Sum.inl) k, congrArg (· ∘ Sum.inr) k⟩, fun k => funext (Sum.rec (congrFun k.1) (congrFun k.2))⟩⟩
theorem l1_mk (L : M1 X g) (h : 2 ≤ g) : ∃ M : OnePunctureFrame X, (⟨M.C.g, M.e⟩ : Σ g, HandleIndex g ≃ X.I) = ⟨g, L.e⟩ ∧ Go' (Set.range L.u) := by
  obtain ⟨B, i, f, φ, cf, cφ, fu, go⟩ := l1_B X
  obtain ⟨-, ur, -, h2, R, _, _, _, _, _, _, q, cq, sq, kq, ix, sf, lf, ka⟩ := onePunctureCurves_CP_holds p X.Q g _ _ L.u X.odd X.pro (l1_F1 L.e h) L.lop.1 L.lop.2.1
  have lo (e) : X.κ e (rel (X.z ∘ L.e ∘ .inl) (X.z ∘ L.e ∘ .inr)) = L.u (.ofAdd (X.χ e)) := by rw [← L.lop.2.1, L.lop.2.2, mul_one]
  obtain ⟨κ, cκ, hκ⟩ := ka X.E X.κ X.con.2.2 fun e => by
    rw [lo, kq]
    have m := ur.le ⟨.ofAdd (X.χ e), rfl⟩
    generalize rel (X.z ∘ L.e ∘ .inl) (X.z ∘ L.e ∘ .inr) = x at m
    exact Subgroup.topologicalClosure_mono (s := Subgroup.zpowers x) (Subgroup.zpowers_le_of_mem (Subgroup.subset_normalClosure (Set.mem_singleton x))) m
  obtain ⟨S, _, _, _, _, _, _, j, ψ, π, k, cj, cψ, cπ, ck, a, b, c, d, e⟩ := l1_sd κ cκ
  have w (s) (l : R →* Multiplicative ℤ_[p]) (y) : l (k s (q y)) = l (q (X.κ (π s) y)) := by
    obtain ⟨t, h⟩ := c s
    simp [h, hκ]
  let C : SurfaceGroupOuterActions.Fr p :=
    { Q := R, E := S, g := g, a := q ∘ X.z ∘ L.e ∘ .inl, b := q ∘ X.z ∘ L.e ∘ .inr, j := j, κ := k, G := X.G.comap π, χ := X.χ.comp π, odd := X.odd, pro := fun U o _ => ix ⟨U, o⟩, sf := sf
      con := ⟨cj, X.con.2.1.comp cπ, ck⟩
      inn := fun s y => ⟨d s y, (b y).2, e _ ▸ Subgroup.mem_sup_right ⟨y, rfl⟩⟩
      geo := l1_geo X cπ fun e => (a e).1
      h2 := fun s l m x y => by
        simpa [om, w] using (h2 (X.κ (π s)).toMonoidHom 1 _ (X.con.2.2.comp (.prodMk_right _)) (by simpa using lo _)).2 (l.comp q) (m.comp q) (x.comp cq) (y.comp cq)
      sm := fun s l cl => sq.forall.2 fun y => by simpa [w] using X.sm (π s) (l.comp q) (cl.comp cq) y
      op := L.op.imp fun N hN v v' x y => by
        obtain ⟨v, rfl⟩ := sq.comp_left v
        obtain ⟨v', rfl⟩ := sq.comp_left v'
        obtain ⟨_, ⟨s, m, rfl⟩, t⟩ := hN v v' (fun l ⟨cl, _⟩ m ⟨cm, _⟩ => by
          obtain ⟨l, c1, rfl⟩ := lf l cl
          obtain ⟨m, c2, rfl⟩ := lf m cm
          exact x l m c1 c2) fun l ⟨cl, _⟩ i => by
          obtain ⟨l, c1, rfl⟩ := lf l cl
          simpa using y l c1 i
        exact ⟨ψ s, by simpa [(a s).1] using m, fun l cl i => by simpa [w, (a s).1] using t (l.comp q) ⟨cl.comp cq, fun _ => map_one _⟩ i⟩ }
  let M : OnePunctureFrame X :=
    { C := C, B := B, e := L.e, u := L.u, q := q, ψ := ψ, i := i, f := f, φ := φ, con := ⟨L.lop.1, cq, cψ, cf, cφ⟩, lop := L.lop.2, cen := L.cen, auxiliaryFullCondition := fu
      cap := ⟨funext (Sum.rec (fun _ => rfl) fun _ => rfl), fun s y => (hκ s y).trans (DFunLike.congr_fun (a s).2 _).symm, MonoidHom.ext fun s => congrArg X.χ (a s).1, e _,
        by rw [MonoidHom.range_eq_map]; exact e ⊤⟩ }
  exact ⟨M, rfl, go _ (punctureLoopGood_holds p X M)⟩
end ProPGrothendieck.SurfaceGroupOuterActions.K.Y
