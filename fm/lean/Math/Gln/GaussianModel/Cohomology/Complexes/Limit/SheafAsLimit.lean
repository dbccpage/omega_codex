import Gln.GaussianModel.Cohomology.Complexes.Limit.Quotient
import Gln.GaussianModel.Cohomology.Complexes.Limit.Basic

noncomputable section
namespace GaussianCohomology.Cut.Limit
open CategoryTheory Limits Filter Topology Function RamanujanBound RamanujanBound.Variety RamanujanBound.Variety.Rep

variable {k ι L : Type} [Field k] {R : ι → Type} [∀ i, Ring (R i)] [∀ i, Algebra k (R i)] [∀ i, Norm (R i)] [∀ i, Neumann (R i)]
  [Ring L] [Algebra k L] [Norm L] [Neumann L] (U : Ultrafilter ι) {π : (∀ i, R i) →ₐ[k] L} {X : Variety k} [X.Projective]
  {E F G : ∀ i, Cx X (R i)} {f : ∀ i, E i ⟶ F i} {g : ∀ i, F i ⟶ G i} {b c : ℕ} {K M N : X.Rep L}

variable (π) in
def Models (E : ∀ i, Cx X (R i)) (N : X.Rep L) : Prop := (∀ᶠ b in atTop, Pure π b E) ∧ (ultralimitCohomology π 0 E).Like N

theorem Pure.models (h : Pure π b E) (e : (ultralimitCohomology π 0 E).Like N) : Models π E N := ⟨(eventually_ge_atTop b).mono fun _ l => h.mono l, e⟩

theorem bijective_part (e : M ≅ N) (a) : Bijective (e.hom.part a) := ⟨part_injective (bijective_iso e).1 a, part_surjective (bijective_iso e).2 a⟩

theorem Reg.exists_map (h : Reg b M) (e : M.Like N) : ∃ w : M ⟶ N.H 0, ∀ n ≥ b, Bijective (w.part (n • X.pol)) :=
  ⟨M.toH ≫ e.some.hom, fun n l => (bijective_part e.some _).comp (bijective_toCohomology_part (h n l).1)⟩

theorem Reg.middle (h : Reg b K) (h' : Reg b N) {u : K ⟶ M} {v : M ⟶ N} (e : ∀ g, Exact (u.part g) (v.part g)) (i : ∀ g, Injective (u.part g))
    (s : ∀ g, Surjective (v.part g)) : Reg b M := fun n l =>
  ⟨Mod.good₂ ((Mod.injective_iff u.mod).2 fun g m hm z => congrArg Part.val ((map_eq_zero_iff _ (i g) (x := ⟨m, hm⟩)).1 (Part.val_eq_zero.1 z)))
    ((Mod.exact_iff u.mod v.mod).2 ⟨Mod.hom_ext' fun g m hm => congrArg Part.val ((e g).apply_apply_eq_zero ⟨m, hm⟩),
      fun g m hm z => mem_range_part.1 ((e g ⟨m, hm⟩).1 (Part.val_eq_zero.1 z))⟩)
    ((Mod.surjective_iff v.mod).2 fun g m hm => mem_range_part.1 (s g ⟨m, hm⟩)) (h n l).1 (h' n l).1, .middle (i _) (e _) (s _) (h n l).2 (h' n l).2⟩

theorem Pure.cocone (h : Pure π b F) (h' : Pure π b G) (t : ∀ i, IsTri (f i) (g i)) (o : ∀ n ≥ b, Surjective ((hmap π 0 g).part (n • X.pol))) :
    Pure π b E ∧ ∀ n ≥ b, Injective ((hmap π 0 f).part (n • X.pol)) := by
  have i n (l : n ≥ b) := injective_of ((exists_connecting π t (-1) 0).choose_spec _).2 (h'.van _ (by omega) n l)
  refine ⟨⟨h.bdd.cocone (t · |>.isExt) h'.bdd, fun j e n l => ?_, (Same.of_sub (fromKer (hmap π 0 g)) _ (fun _ _ => injective_fromKer ..) i
    fun _ _ x => (exact_fromKer _ _ x).symm.trans (exact_limitCohomologyMap π t 0 _ x)).reg.1 (h.reg.ker h'.reg _ o)⟩, i⟩
  obtain ⟨δ, x⟩ := exists_connecting π t (j - 1) j
  have := h.van j e n l
  exact subsingleton_of (x _).1 (x _).2 (exact_limitCohomologyMap π t j _) ((eq_or_ne (j - 1) 0).elim (· ▸ o n l) fun e _ => ⟨0, (h'.van _ e n l).elim ..⟩) (injective_of_subsingleton _)

variable (π) in
theorem Reg.exists_pure {M : X.Rep (∀ i, R i)} (r : Reg b M) :
    ∃ E, Pure π b E ∧ (ultralimitCohomology π 0 E).Like (M.map π) ∧ ∀ i, (E i).Degrees b {0} ∧ (E i).cl = (M.map (Pi.evalAlgHom k R i)).cl := by
  have a i := r.map (Pi.evalAlgHom k R i)
  have c n (l : n ≥ b) := exists_realModuleDim_le (r n l).2 fun i => ((M.isMap (Pi.evalAlgHom k R i)).induced _).induces
  obtain ⟨B, d, s⟩ := sheaves π a c 0
  exact ⟨_, ⟨B, fun _ => van_of_degrees π d, s.reg.1 ((reg_family a c).map π)⟩, ((r.same π).trans s).like.symm,
    fun i => ⟨d i, by rw [Cx.cl_shift, Cx.cl_of (a i).isSheaf]; simp⟩⟩

theorem reg_H {E : Cx X L} (f : isFin _ E) (d : E.Degrees b {0}) : Reg b ((Cx.H X L 0).obj E) :=
  have r := Reg.of_regularFrom (Cx.regularFrom_H f d)
  have e := (Cx.CohomologyZeroIsoSections X L).app E ≪≫ (Cx.Γ X L).mapIso ((Cx.iso_H d).some ≪≫ (Cx.iso_of_like (like_H _)).some)
  (Same.of e.hom fun _ _ => bijective_part ..).reg.2 ((Same.of ((Cx.toΓ X L).app _) fun n l => have ⟨g, _, _⟩ := r n l; Cx.toΓ_part g).reg.1 r)

theorem Bdd.pure (h : Bdd E) (d : ∀ i, (E i).Degrees b {0}) : Pure π b E ∧ ClassSpace.Lim U π (E · |>.cl) (ultralimitCohomology π 0 E).cl :=
  have r := reg_family (fun i => reg_H (h.fin i) (d i)) fun n _ => (h.le (n • X.pol) 0).imp fun _ l i => (ENNReal.toReal_mono (by simp) (l i)).trans (by simp)
  ⟨⟨h, fun _ => van_of_degrees π d, r.map π⟩, .of_sheaf r.isSheaf (fun i => (exists_proj _ i).choose_spec.1.like.cl.trans (Cx.cl_H (h.fin i) (d i))) rfl⟩

theorem Pure.lim (h : Pure π b E) (d : ∀ i, (E i).Degrees b (.Iic 0)) : ClassSpace.Lim U π (E · |>.cl) (ultralimitCohomology π 0 E).cl := by
  obtain ⟨m, e⟩ : ∃ m : ℕ, ∀ i, (E i).Degrees b (.Ici (-m)) := h.bdd.deg.imp fun _ z i _ _ j _ => z j (by grind) _ i
  induction m generalizing b E with
  | zero => exact (h.bdd.pure U (b := b) fun i => ((d i).inter (e i)).mono).2
  | succ m ih =>
    obtain ⟨C, s⟩ := Cx.exists_syzygy X b
    choose F M t _ p q le using fun i => s _ _ (h.bdd.fin i) (d i)
    have ⟨N, z⟩ := h.bdd.deg
    have B : Bdd fun i => (Cx.of X _).obj (M i) := .of_ray p fun n _ => by
      obtain ⟨D, l⟩ := (polar X).axes.exists_tsum_cohomologyLength_le (n • X.pol)
      refine Solid.bounded.mul (Solid.bounded.mul ?_ C le) D fun i => le_trans (by simpa using ENNReal.le_tsum 0) (l _ (((polar X).toLarge _).obj ((Cx.of X _).obj (M i))))
      exact Solid.bounded.mono (Solid.bounded.sum (.range (X.width + 2)) fun n _ => Solid.bounded.sum (.Icc (-N : ℤ) N) fun j _ => h.bdd.le (n • X.pol) j) fun i =>
        (Axes.Large.esize_eq (E := ((polar X).toLarge _).obj _) N fun j l n _ => by simp [z j l]).trans_le <| Finset.sum_le_sum fun n _ => by
          simp only [Polar.cohomologyDim_toLarge]; exact (tsum_eq_sum fun j m => z j (by grind) _ i).le
    obtain ⟨P, l⟩ := B.pure U (π := π) p
    choose f g t using t
    have o n (l : n ≥ _) := surjective_of ((exists_connecting π t 0 1).choose_spec _).1 (van_of_degrees π q (by simp) n l)
    obtain ⟨Q, i⟩ := P.cocone h.mono t o
    have s := Short.of_ray (hmap π 0 f) (hmap π 0 g) X.ample_pol (g := (b + gap X + gap X) • X.pol) fun n => by
      rw [← add_smul]; exact ⟨i _ le_self_add, exact_limitCohomologyMap π t _ _, o _ le_self_add⟩
    simpa only [s.cl Q.reg.isSheaf h.reg.isSheaf, fun i => (t i).isExt.cl (Q.bdd.fin i) (h.bdd.fin i), add_sub_cancel_left] using
      l.sub (ih Q q fun i => (p i).ext₁ (t i).isExt ((e i).mono (J := .Ici (-m - 1))))

variable [IsUltra U π]
include U

theorem exists_pure (r : N.RegularFrom X.pol (b • X.pol)) :
    ∃ E, Pure π (b + X.width + gap X + loss X) E ∧ (ultralimitCohomology π 0 E).Like N ∧ ClassSpace.Lim U π (E · |>.cl) N.cl := by
  replace r := Reg.of_regularFrom r
  have := (r (b + X.width) le_self_add).2.1
  obtain ⟨m, f, o⟩ := Module.Finite.exists_fin' L ((N.H 0).Part ((b + X.width) • X.pol))
  obtain ⟨F, P, e, d⟩ := (reg_free (X := X) (Λ := ∀ i, R i) (t := b + X.width) m le_rfl).exists_pure π
  obtain ⟨w, i⟩ := P.reg.exists_map (N := free X L m (b + X.width)) <| e.trans <|
    ((isMap _ π).twist _).like.trans ((like_map_times π X.O (induced_free _ m).choose_spec.1).twist _)
  obtain ⟨G, g, Q, e, -, d'⟩ := P.exists_quotient U (w ≫ Variety.Rep.mapH ((N.H 0).fromFree f) 0) (Reg.of_regularFrom r.regularFrom).mono fun n l => by
    have s : Surjective (((N.H 0).fromFree f).part (n • X.pol)) := fun x => mem_range_part.2 <| r.mem le_rfl (by omega) (A := ((N.H 0).fromFree f).hom.range)
      (o.forall.2 fun v => ⟨(1 : X.A) ⊗ₜ v, ((N.H 0).fromFree_tmul ..).trans (one_smul ..)⟩) x
    exact Surjective.comp (g := (Variety.Rep.mapH ((N.H 0).fromFree f) 0).part _)
      (.of_comp (g := (free X L m (b + X.width)).toH.part _) ((bijective_toCohomology_part (r n (by omega)).1).2.comp s)) (i n l).2
  replace e := e.trans ((like_H N).trans (like_H _)).symm
  exact ⟨G, Q, e, e.cl ▸ Q.lim U fun i => d' i (d i).1.mono⟩

theorem exists_models (s : N.IsSheaf) : ∃ E, Models π E N ∧ ClassSpace.Lim U π (E · |>.cl) N.cl :=
  have ⟨b, r⟩ := (s.eventually X.ample_pol 0).exists
  (exists_pure U (π := π) (b := b) (r.cast (zero_add _))).imp fun _ h => ⟨h.1.models h.2.1, h.2.2⟩

theorem Models.exists_isExt (h : Models π F M) (s : K.Short M N) (a : K.IsSheaf) (c : N.IsSheaf) :
    ∃ E G, Models π E K ∧ Models π G N ∧ ∀ i, (F i).cl = (E i).cl + (G i).cl := by
  obtain ⟨u, v, s⟩ := s.exists_shortExact
  obtain ⟨b, P, r, r'⟩ := (h.1.and ((((like_H K).isSheaf a).eventually X.ample_pol 0).and (((like_H N).isSheaf c).eventually X.ample_pol 0))).exists
  rw [zero_add] at r r'
  obtain ⟨w, i⟩ := P.reg.exists_map (h.2.trans (like_H M))
  obtain ⟨G, g, Q, e, z, -⟩ := P.exists_quotient U (w ≫ Variety.Rep.mapH v 0) (.of_regularFrom r') fun n l =>
    (surjective_of ((long s _).bδ 0) (degreeCohomology_eq_bot_iff.1 (((on_ray (Q := (K.H 0).Fine)).2 r n l).higher 0))).comp (i n l).2
  choose E f t using fun i => IsTri.cocone (g i)
  obtain ⟨T, j⟩ := P.mono.cocone Q t (z · · |>.1)
  refine ⟨E, G, T.models (.trans (Same.of_sub (hmap π 0 f ≫ w) (Variety.Rep.mapH u 0) (fun n l => (i n (by omega)).1.comp (j n l)) (fun _ _ => (long s _).inj)
    fun n l => (i n (by omega)).2.forall.2 fun x => ?_).like ((like_H K).trans (like_H _)).symm), Q.models (e.trans ((like_H N).trans (like_H _)).symm),
    fun i => (t i).isExt.cl (T.bdd.fin i) (Q.bdd.fin i)⟩
  exact (exists_congr fun _ => (i n (by omega)).1.eq_iff).trans ((exact_limitCohomologyMap π t 0 _ x).symm.trans (((z n l).2 x).trans ((long s _).ab 0 (w.part _ x))))

theorem Bdd.tendsto_esize (h : Bdd E) (z : ∀ j ≠ 0, Van π b j E) : Tendsto (fun i => (esize ((Cx.twist X _ (b • X.pol)).obj (E i))).toReal) U
    (𝓝 (∑ n ∈ .range (X.width + 2), rdim L ((ultralimitCohomology π 0 E).Part ((n + b) • X.pol)))) := by
  obtain ⟨N, e⟩ := h.esize_twist b
  simp only [e, fun i => ENNReal.toReal_sum (s := .range (X.width + 2)) fun n _ => (ENNReal.sum_ne_top (s := .Icc (-N : ℤ) N)).2 fun j _ => h.ne_top i ((n + b) • X.pol) j,
    fun i a s => ENNReal.toReal_sum (s := s) fun j _ => h.ne_top i a j]
  refine tendsto_finsetSum _ fun n _ => ?_
  convert tendsto_finsetSum (.Icc (-N : ℤ) N) fun j _ => h.tendsto U π ((n + b) • X.pol) j
  exact (Finset.sum_eq_single_of_mem (f := fun j => rdim L ((ultralimitCohomology π j E).Part _)) 0 (by simp) fun j _ e => have := z j e (n + b) le_add_self; realDim_of_subsingleton).symm

omit U in
variable (X) in
theorem exists_norm_le (b : ℕ) : ∃ C ≥ (0 : ℝ), ∀ {R : Type} [Ring R] [Norm R] [Neumann R] [Algebra k R] {E : Cx X R}, isFin _ E →
    ‖E.cl‖ ≤ C * (esize ((Cx.twist X _ (b • X.pol)).obj E)).toReal := by
  obtain ⟨C, _, l⟩ := Cx.exists_norm_cl_le X
  obtain ⟨D, _, t⟩ := ClassSpace.exists_norm_twist_le (-(b • X.pol))
  refine ⟨D * C, by positivity, fun f => ?_⟩
  grw [mul_assoc, ← l, ← t, Cx.cl_twist f]; simp

theorem Pure.near (h : Pure π b E) (h' : Pure π b F) (i : ∀ n ≥ b, Bijective ((hmap π 0 f).part (n • X.pol))) : Tendsto (fun i => ‖(F i).cl - (E i).cl‖) U (𝓝 0) := by
  choose G g t using fun i => IsTri.cone (f i)
  have B := h.bdd.cone (t · |>.isExt) h'.bdd
  have i j n (l : n ≥ b) : Bijective ((hmap π j f).part (n • X.pol)) :=
    (eq_or_ne j 0).elim (· ▸ i n l) fun e => ⟨fun _ _ _ => (h.van j e n l).elim .., fun _ => ⟨0, (h'.van j e n l).elim ..⟩⟩
  have z j : Van π b j G := fun n l =>
    have ⟨_, x⟩ := exists_connecting π t j _ rfl; subsingleton_of (exact_limitCohomologyMap π t j _) (x _).1 (x _).2 (i _ n l).2 (i _ n l).1
  obtain ⟨C, -, l⟩ := exists_norm_le X b
  have _z n := z 0 (n + b) le_add_self
  refine squeeze_zero (by simp) (fun i => le_trans ?_ (l (B.fin i))) (by simpa using (B.tendsto_esize U fun j _ => z j).const_mul C)
  rw [(t i).isExt.cl (h.bdd.fin i) (B.fin i), add_sub_cancel_left]

theorem Models.near (h : Models π E N) (h' : Models π F N) : Tendsto (fun i => ‖(E i).cl - (F i).cl‖) U (𝓝 0) := by
  obtain ⟨b, P, Q⟩ := (h.1.and h'.1).exists
  obtain ⟨u, p⟩ := P.reg.exists_map h.2
  obtain ⟨v, q⟩ := Q.reg.exists_map h'.2
  have one {E F : ∀ i, Cx X (R i)} (f : ∀ i, E i ⟶ F i) (g : ∀ i, F i ⟶ E i) (e : ∀ i, f i ≫ g i = 𝟙 _) a x : (hmap π 0 g).part a ((hmap π 0 f).part a x) = x := by
    obtain ⟨x, rfl⟩ := mk_surjective π _ (IsUltra.surjective U) a x
    rw [← LinearMap.comp_apply, ← limitCohomologyMap_comp₂, limMap_mk]
    simp only [e, CategoryTheory.Functor.map_id]; rfl
  have t i := IsTri.biprod (E i) (F i)
  have l := one (fun i => (biprod.inl : _ ⟶ E i ⊞ F i)) (fun _ => biprod.fst) (by simp)
  have r := one (fun i => (biprod.inr : _ ⟶ E i ⊞ F i)) (fun _ => biprod.snd) (by simp)
  have z a x : (hmap π 0 fun i => (biprod.fst : E i ⊞ F i ⟶ _)).part a ((hmap π 0 fun _ => biprod.inr).part a x) = 0 := by
    obtain ⟨x, rfl⟩ := mk_surjective π _ (IsUltra.surjective U) a x
    rw [← LinearMap.comp_apply, ← limitCohomologyMap_comp₂, limMap_mk]
    simp only [biprod.inr_fst, Functor.map_zero]; exact map_zero _
  have S : Pure π b fun i => E i ⊞ F i := ⟨P.bdd.ext (t · |>.isExt) Q.bdd, fun j e n l => Space.subsingleton (exact_limitCohomologyMap π t j _) (P.van j e n l) (Q.van j e n l),
    P.reg.middle Q.reg (exact_limitCohomologyMap π t 0) (fun a => LeftInverse.injective (l a)) fun a x => ⟨_, r a x⟩⟩
  obtain ⟨w, a, c⟩ : ∃ w : (ultralimitCohomology π 0 fun i => E i ⊞ F i) ⟶ N.H 0, (∀ a x, w.part a ((hmap π 0 fun _ => biprod.inl).part a x) = u.part a x) ∧
      ∀ a x, w.part a ((hmap π 0 fun _ => biprod.inr).part a x) = v.part a x := by
    have e {A : X.Rep L} (f : A ⟶ _) (g : A ⟶ _) a x : (f ≫ u + g ≫ v).part a x = u.part a (f.part a x) + v.part a (g.part a x) := rfl
    exact ⟨(hmap π 0 fun _ => biprod.fst) ≫ u + (hmap π 0 fun _ => biprod.snd) ≫ v,
      fun a x => by rw [e, l, (exact_limitCohomologyMap π t 0 a).apply_apply_eq_zero, map_zero, add_zero], fun a x => by rw [e, r, z, map_zero, zero_add]⟩
  obtain ⟨G, g, T, -, e, -⟩ := S.exists_quotient U w (.of_regularFrom (h.2.regularFrom P.reg.regularFrom)) fun n l => (p n l).2.forall.2 fun x => ⟨_, a _ x⟩
  have key {D} (P : Pure π b D) (f : ∀ i, D i ⟶ _) (u : _ ⟶ _) (p : ∀ n ≥ b, Bijective (Hom.part u (n • X.pol))) (a : ∀ a x, w.part a ((hmap π 0 f).part a x) = Hom.part u a x) :=
    P.mono.near U T (f := fun i => f i ≫ g i) fun n l => by
      rw [limitCohomologyMap_comp₂]
      refine ⟨(injective_iff_map_eq_zero _).2 fun x z => (map_eq_zero_iff _ (p n (by omega)).1).1 (a _ x ▸ ((e n l).2 _).1 z), (e n l).1.forall.2 fun x => ?_⟩
      exact ((p n (by omega)).2 (w.part _ x)).imp fun y z => by rw [LinearMap.comp_apply, ← sub_eq_zero, ← map_sub, (e n l).2, map_sub, a, z, sub_self]
  exact squeeze_zero (by simp) (fun i => by simpa only [dist_eq_norm] using dist_triangle_left (E i).cl (F i).cl (G i).cl) (by simpa using (key P _ u p a).add (key Q _ v q c))

end GaussianCohomology.Cut.Limit
