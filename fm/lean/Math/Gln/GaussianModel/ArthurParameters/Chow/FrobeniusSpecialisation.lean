import Gln.GaussianModel.ArthurParameters.Chow.FrobeniusThickeningGraph
import Gln.GaussianModel.ArthurParameters.Degeneration.FormalChart.SpecialisationDegree

set_option linter.unusedSectionVars false
noncomputable section
namespace ArthurParameters.Cut.Special.Leads
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] [IsAlgClosed k] {X Y : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T} {R : 𝒦.Rees}
  {c : 𝒦.Sites} {x : X.Point} (p : ℕ) [Fact p.Prime] [CharP k p]

theorem like_pull {U V : X.Mod} (f : Map Y X) : Mod.Like .univ U V → Mod.Like .univ (f.pull U) (f.pull V)
  | ⟨P, u, v, a, b⟩ => ⟨f.pull P, f.pullMap u, f.pullMap v, a.pull f, b.pull f⟩

theorem like_quot (f : Map Y X) {I J} [X.Homog I] [Y.Homog J] (e : I.map f.ring = J) : Mod.Like .univ (f.pull (X.O.quot I)) (Y.O.quot J) :=
  Stack.like_pull_quot f I J e.le fun v _ m => ⟨1, v.ideal.one_notMem, Ideal.mul_mem_left _ _ (e.ge m)⟩

theorem like_frobenius (f : Map Y X) (V : X.Mod) (n) : Mod.Like .univ (f.pull ((X.frobenius p n).pull V)) ((Y.frobenius p n).pull (f.pull V)) :=
  .of_iso (((X.frobenius p n).pullComp V f (f.frobenius_comm p n)).symm ≪≫ f.pullComp V _)

theorem flat_frobenius [Algebra.FiniteType k X.A] {I} (h : X.SmoothAlong I) (n) : (X.frobenius p n).FlatOn (X.zeros I) := 
  Map.flatOn_of_height _ h.regular (fun y m => h.regular _ (by rwa [frobenius_pt])) (by simp)

variable [G : Fact R.Good] [IsDomain X.A] [X.Projective] [X.Integral] [C.Smooth] (L : Leads R c) {y : (T c.1).Pt} (core : y.Core)

include core in
theorem degree_like (V : R.M.Mod) [Module.Finite R.M.A V] (N : X.Mod) [Module.Finite X.A N] (like : Mod.Like .univ (L.out.pull V) ((satMap 1).pull N))
    (inj : R.M.InjOn (Glue.covering R).Z (V.mul (R.form c)).hom) : (T c.1).degree y.up (moduleKClass _ (L.map.pull V)) = chi ((𝒦.chart c.2).pt y.base) N := by
  obtain ⟨P⟩ : Nonempty (Probe y) := inferInstance
  obtain ⟨F, zero, one, ker⟩ := L.exists_family core P
  obtain ⟨model, h⟩ := sat_measure (B := ℤ) (θ := (1 : X.Form)) one_ne_zero
  have add := isAdditive_chi (y := (𝒦.chart c.2).pt y.base) fun x l => Covering.Smooth.out x (mem_zeros_of_le (𝒦.core_subset c.2 ⟨_, core, rfl⟩) l)
  obtain ⟨μ, meas, eq⟩ := h _ add fun V _ d => chi_eq_zero fun x _ => Set.disjoint_left.1 d x.ideal.one_notMem
  have coker (V : R.M.Mod) [Module.Finite R.M.A V] (inj : R.M.InjOn (Glue.covering R).Z (V.mul (R.form c)).hom) :
      (T c.1).degree y.up (Stack.special L.cls (R.form c) V) = (T c.1).degree y.up (moduleKClass _ (L.map.pull V)) := by
    have null : R.M.Null (Mod.ker (V.mul (R.form c))) := (Mod.null_iff _).2 <| Set.eq_empty_of_forall_notMem fun _ m =>
      Set.disjoint_left.1 (injOn_iff_disjoint.1 inj) ((Glue.covering_Z R).ge (.inl ⟨c, (Stack.on_ker_mul (V := V) .of_finite (R.form c)).2 m⟩)) m
    rw [Stack.special, L.additive.null null, sub_zero, cls_coker]; exact Cone.degree_twist (Cone.mem_core.1 core) _ _
  rw [← coker V inj, ← eq _ inferInstance, ← meas.of_like .of_finite .of_finite like]
  refine eq_of_flat (Covering.Smooth.out (C := Glue.covering R)) ((Stack.isAdditive_special (s := R.form c) L.additive).map ((T c.1).degree y.up))
    ((meas.pull L.immersion_out.flatOn).map (Int.castAddHom ℂ)) (fun V _ flat => ?_) V
  have mem v : F.pt v ∈ (Glue.covering R).Z := Ideal.mul_le_inf.trans <| inf_le_right.trans <| Ideal.map_le_iff_le_comap.2 <|
    le_of_forms fun s m => (F.mem_pt (R.map_mem s.mem)).2 (ker s m ▸ zero_mem _)
  obtain ⟨b, const⟩ := have : (P.e.toCut _ (P.immersion core).ker).Linear := ⟨Map.Linear.commutes (f := P.e)⟩
    exists_euler (P.immersion core).toCut (onto_toCut (P.immersion core) (P.onto core)) P.e_deg (F.pull V) ((flat.pull F).mono fun v _ => mem v)
  have fibre {Y : Variety k} {f : Map Y R.M} {j : Map P.V Y} {r} (e : F.comp (evalAt P.V r) = f.comp j) : Y.FlatOn (.range j.pt) (f.pull V) ∧ (j.pull (f.pull V)).euler 0 = b :=
    ⟨(flat.pull f).mono (Set.range_subset_iff.2 fun v => by rw [Set.mem_preimage, ← Map.pt_comp, ← e, Map.pt_comp]; exact mem _),
      by rw [← euler_iso (f.pullComp V j), euler_iso (F.pullComp V _ e), const]⟩
  obtain ⟨N, u, fin, i⟩ := model (L.out.pull V) .of_finite
  have imm := P.immersion_toBase core (𝒦.chart c.2) L.ample
  have : ((P.toBase core (𝒦.chart c.2)).toCut _ imm.ker).Linear := ⟨Map.Linear.commutes (f := P.toBase core _)⟩
  rw [coker V (injOn_smul flat (mul_right_injective₀ (R.t_ne c))), degree_moduleKClass core P .of_finite (fibre zero).1, (fibre zero).2, meas.of_isoOn .of_finite u i, eq N fin, chi,
    altSum_of_flat imm.toCut (onto_toCut imm (P.onto_toBase core _)) (f := satMap 1) (j := P.toSec core (𝒦.chart c.2)) (Map.cutMap_toCut ..).symm (immersion_sat _).flatOn
      ((i.mono (Set.subset_univ _)).flatOn_iff.2 (fibre one).1), Mod.euler_congr (Map.pullMap _ u) (i.pull _), (fibre one).2]
  rfl

theorem like_initial {y : R.M.Point} (o : R.Over y x) (I : Ideal (T c.1).stack.A) [(T c.1).stack.Homog I] (J : Ideal (cone (T c.1)).A) [(cone (T c.1)).Homog J]
    (le : (𝒦.chart c.2).leads x ≤ J) (ge : ∀ u ∈ J, u ∈ (𝒦.chart c.2).leads x) (mem : ∀ a : (T c.1).stack.Form, a.val ∈ I ↔ (satMap (T c.1).θ).ring a.val ∈ J) :
    Mod.Like .univ (L.map.pull y.sheaf) ((satMap (T c.1).θ).pull ((T c.1).stack.O.quot I)) := by
  have forms (S : Ideal (cone (T c.1)).A) [(cone (T c.1)).Homog S] (w : (cone (T c.1)).Point) (h : ∀ d, ∀ u ∈ (cone (T c.1)).deg d, u ∈ J → ∃ b ∉ w.ideal, b * u ∈ S) :
      ∀ a ∈ J, ∃ b ∉ w.ideal, b * a ∈ S := fun a m => ((cone (T c.1)).O.exists_form_of_deg (S := S) (T := J) h m).elim fun _ h => ⟨_, h⟩
  refine (Stack.like_pull_quot L.map y.ideal J ?_ fun w => forms _ w fun d u h m => ?_).trans
    (Stack.like_pull_quot (satMap _) I J (Ideal.map_le_iff_le_comap.2 (le_of_forms fun a => (mem a).1)) fun w => forms _ w fun d u h m => ?_).symm
  · exact Ideal.map_le_iff_le_comap.2 (le_of_forms fun f m => le (Ideal.subset_span ⟨_, _, _, L.val_mem f, (L.val_mem_van o f).2 m, L.val_fil f, (L.lead_eq f).symm⟩))
  · obtain ⟨a, n', m⟩ := local_span (P := (ptOf w).ideal) (I := y.ideal.map L.lead.toRingHom) (by
      rintro _ ⟨g, n, f, h, v, fil, rfl⟩
      obtain ⟨s, a, ne, deg, e⟩ := L.has (ptOf w) h fil
      refine ⟨_, ne, Set.mem_of_eq_of_mem ?_ (Ideal.mem_map_of_mem L.lead.toRingHom ((L.val_mem_van o a).1 (e ▸ Ideal.mul_mem_left _ _ v)))⟩
      rw [L.lead_eq, ← Chart.coeff_mul (L.val_fil s) fil, ← deg, ← e, ← L.lead_eq]; rfl) _ (ge u m)
    exact ⟨a, mem_ptOf.not.1 n', m⟩
  obtain ⟨s, n, a, d, e⟩ := (immersion_sat (T c.1).θ).surj w h
  exact ⟨_, n, e ▸ Ideal.mem_map_of_mem _ ((mem ⟨_, a, d⟩).2 (e ▸ J.mul_mem_left _ m))⟩

include core L in
theorem chi_power (x : X.Point) (n) :
    chi ((𝒦.chart c.2).pt y.base) ((X.frobenius p n).pull x.sheaf) = chi y.base (((T c.1).B.frobenius p n).pull ((T c.1).B.O.quot ((𝒦.chart c.2).initial x))) := by
  obtain ⟨w, o⟩ := G.out.up x
  obtain ⟨N, _, a, b⟩ : ∃ N : (T c.1).stack.Mod, Module.Finite (T c.1).stack.A N ∧ Mod.Like .univ (L.map.pull w.sheaf) ((satMap (T c.1).θ).pull N) ∧
      Mod.Like .univ ((T c.1).forget.pull N) ((T c.1).B.O.quot ((𝒦.chart c.2).initial x)) :=
    ⟨(T c.1).stack.O.quot ((𝒦.chart c.2).initial x : Ideal (T c.1).stack.A), inferInstance,
      L.like_initial o _ ((𝒦.chart c.2).leads x) le_rfl (fun _ => id) fun a => ⟨fun m => Chart.initial_le _ m, fun m => Ideal.subset_span ⟨_, a.mem, m⟩⟩,
      like_quot (T c.1).forget (I := (𝒦.chart c.2).initial x) (Ideal.map_id ((𝒦.chart c.2).initial x))⟩
  have inj := (flat_frobenius p (Covering.Smooth.out (C := Glue.covering R)) n).injOn (Set.mapsTo_univ _ _) (u := w.sheaf.mul (R.form c))
    (.of_injective fun (a b : R.M.A ⧸ w.ideal) (e : (R.form c).val • a = (R.form c).val • b) =>
      mul_left_cancel₀ (mt Ideal.Quotient.eq_zero_iff_mem.1 (o.off c)) ((Algebra.smul_def ..).symm.trans (e.trans (Algebra.smul_def ..))))
  have eq : (R.M.frobenius p n).pullLin (w.sheaf.mul (R.form c)).hom = LinearMap.lsmul R.M.A _ ((R.form c).val ^ p ^ n) := 
    LinearMap.ext_on_range (Map.span_toPull ..) fun m => (Map.pullLin_toPull ..).trans (map_smulₛₗ ((R.M.frobenius p n).toPull w.sheaf) (R.form c).val m)
  have := L.degree_like core ((R.M.frobenius p n).pull w.sheaf) ((X.frobenius p n).pull x.sheaf)
    (((like_frobenius p _ _ n).trans (like_pull _ (L.like_out o))).trans (like_frobenius p _ _ n).symm) <| injOn_iff.2 fun x m v (z : (R.form c).val • v = 0) =>
      injOn_iff.1 inj x m v (by rw [eq, LinearMap.lsmul_apply, ← pow_sub_one_mul (NeZero.ne (p ^ n)), mul_smul, z, smul_zero])
  rw [measure_moduleKClass.of_like .of_finite .of_finite (((like_frobenius p _ _ n).trans (like_pull _ a)).trans (like_frobenius p _ _ n).symm), moduleKClass_pull,
    Cone.degree_of (Cone.mem_core.1 core) .of_finite] at this
  exact (Int.cast_injective this).symm.trans (((like_frobenius p _ _ n).trans (like_pull _ b)).apply_eq (Cone.isAdditive_chi _) (.of_finite (Set.subset_univ _)))

end ArthurParameters.Cut.Special.Leads
