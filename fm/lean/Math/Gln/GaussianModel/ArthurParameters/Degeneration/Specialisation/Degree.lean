import Gln.GaussianModel.ArthurParameters.Degeneration.Specialisation.DivisorKTheory
import Gln.GaussianModel.ArthurParameters.Degeneration.ReesDegeneration.SeshadriJets

noncomputable section
namespace ArthurParameters.Cut.Special
open RamanujanBound Variety Function CategoryTheory
variable {k : Type} [Field k] {X : Variety k} {Γ : Type} [Group Γ] {C : X.Covering Γ} {T : Bool → Cone k} {𝒦 : Carrier C T} {R : 𝒦.Rees} [G : Fact R.Good]
  {c : 𝒦.Sites} {V : R.M.Mod} {x : X.Point}
set_option linter.unusedSectionVars false

theorem relevant_of_off (P : Ideal R.M.A) [p : P.IsPrime] (off : ∀ c, R.t c ∉ P) (h : ¬ X.irr ≤ P.comap R.ring) : ¬ R.M.irr ≤ P := fun l => by
  obtain ⟨y, o⟩ := G.out.up (.of _ h)
  obtain ⟨f, m, n⟩ := y.exists_form
  obtain ⟨s, a, α, β, n', e⟩ := Glue.exists_clear o f.mem
  exact y.isPrime.mul_notMem n' n (e ▸ Ideal.mul_mem_right _ _ ((o.mem _).2 ((mem_core a.mem).2
    ((p.mem_or_mem (e ▸ P.mul_mem_left _ (l m))).resolve_right (prod_mem (S := P.primeCompl) fun c _ => _root_.pow_mem (off c) _)))))

theorem degree_moduleKClass {T : Cone k} {y : T.Pt} (core : y.Core) (P : Probe y) {N : (cone T).Mod} (o : (cone T).Coherent N) (flat : (cone T).FlatOn (.range P.j.pt) N) :
    T.degree y.up (moduleKClass T N) = (P.j.pull N).euler 0 := by
  obtain ⟨V, u, _, i⟩ := exists_model o
  have a n := (RightExact.acyclic_of_injOn (T := T.forget.rightExact) (U := .univ) (Map.flatOn_of_ring (f := T.forget) (RingHom.Flat.id T.B.A)) V).null n
  have e := T.forget.altSum_tor_comp (T.B.cutMap y.base.ideal) (V := V) (Filter.eventually_atTop.2 ⟨1, fun | n + 1, _ => a n⟩)
    (fun n => finOn_cut (fun x _ => T.smooth x (by simp)) (T.forget.on_tor (S := .univ) (.of_finite (Set.subset_univ _)) n)) (isAdditive_euler .univ 0)
  have : (P.e.toCut _ (P.immersion core).ker).Linear := ⟨Map.Linear.commutes (f := P.e)⟩
  rw [altSum_of_flat (P.immersion core).toCut (onto_toCut (P.immersion core) (P.onto core)) (g := T.forget.comp (T.B.cutMap y.base.ideal)) (f := satMap T.θ) (j := P.j)
    (Map.ext (RingHom.ext fun a => (P.j_ring _).trans (P.e_ring a).symm) (AddMonoidHom.ext P.j_deg)) (immersion_sat _).flatOn
    ((i.mono (Set.subset_univ _)).flatOn_iff.2 flat)] at e
  rw [measure_moduleKClass.of_isoOn o u i, moduleKClass_pull, Cone.degree_of (Cone.mem_core.1 core) .of_finite, ← Mod.euler_congr (P.j.pullMap u) (i.pull P.j), e]
  exact congrArg _ (altSum_eq_first (l := chi y.base) (H := T.forget.tor V) fun n => (Cone.isAdditive_chi _).null (a n)).symm

namespace Leads
variable [IsDomain X.A] (L : Leads R c)

def out : Map (Sat.variety (1 : X.Form)) R.M := ⟨L.val.toRingHom, .fst X.G (𝒦.Sites → ℤ), fun h => L.val_mem ⟨_, _, h⟩,
  irr_le_of_points (Y := Sat.variety (1 : X.Form)) _ (fun s => ⟨_, L.val_mem s⟩) fun w => relevant_of_off (p := w.isPrime.comap _) _
    (fun c m => w.ideal.one_notMem (Set.mem_of_eq_of_mem (L.val_t c).symm m)) fun l => (satMap 1).irr_not_le w fun a m => Set.mem_of_eq_of_mem (s := (w.ideal : Set _)) (L.val_ring a).symm (l m)⟩

theorem immersion_out : Immersion L.out ⊥ where
  ker := by simp
  inj w a z := ⟨1, by simpa using w.ideal.one_notMem, by simp [L.val_inj a z]⟩
  surj w g b m := by
    obtain ⟨s, n, a, d, e⟩ := (immersion_sat (1 : X.Form)).surj w (g := g.1) m
    have val (a : X.A) (α : 𝒦.Sites → ℕ) : L.out.ring (R.ring a * ∏ c, R.t c ^ α c) = (satMap 1).ring a := show L.val _ = toSec X a by simp [L.val_ring, L.val_t]
    refine ⟨⟨_, _, R.M.mul_mem (R.map_mem s.mem) (Glue.prod_mem_deg fun c => (g.2 c - R.low g.1 c).toNat) rfl⟩, by rwa [val], _,
      R.M.mul_mem (R.map_mem d) (Glue.prod_mem_deg fun c => (R.low g.1 c - g.2 c).toNat) (Prod.ext (add_right_comm s.deg g.1 0) (funext fun c => ?_)), by rwa [val, val]⟩
    change R.low (s.deg + g.1) c + -((R.low g.1 c - g.2 c).toNat : ℤ) = R.low s.deg c + -((g.2 c - R.low g.1 c).toNat : ℤ) + g.2 c
    rw [map_add, Pi.add_apply]; omega
  deg _ e := ⟨((e, 0) : 𝒦.Deg), Set.mem_of_eq_of_mem (sub_self e) (zero_mem _)⟩

theorem like_out {y : R.M.Point} (o : R.Over y x) : Mod.Like .univ (L.out.pull y.sheaf) ((satMap 1).pull x.sheaf) := by
  obtain ⟨w, rfl⟩ := sat_onto (θ := 1) x.ideal.one_notMem
  have ge (v : (Sat.variety (1 : X.Form)).Point) u (m : u ∈ w.ideal) : ∃ b ∉ v.ideal, b * u ∈ ((satMap 1).pt w).ideal.map (satMap (1 : X.Form)).ring := by
    obtain ⟨s, n, a, e⟩ := Sat.exists_den (θ := (1 : X.Form)) u (sat_off v)
    exact ⟨_, ((satMap 1).mem_pt s.mem).not.1 n, Set.mem_of_eq_of_mem e (Ideal.mem_map_of_mem (satMap (1 : X.Form)).ring
      (Sat.of_mem_one.1 (e ▸ Ideal.mul_mem_left _ _ ((sat_ideal w).le m))))⟩
  exact (Stack.like_pull_quot L.out y.ideal w.ideal (Ideal.map_le_iff_le_comap.2 (le_of_forms fun f m => (sat_ideal w).ge ((L.val_mem_van o f).2 m)))
    fun v u m => (ge v u m).imp fun _ h => ⟨h.1, Ideal.map_le_iff_le_comap.2 (fun a m => Ideal.mem_comap.2
      (Set.mem_of_eq_of_mem (L.val_ring a).symm (Ideal.mem_map_of_mem L.out.ring ((o.mem a).2 m)))) h.2⟩).trans
    (Stack.like_pull_quot (satMap 1) _ w.ideal ((satMap 1).le_pt.1 le_rfl) ge).symm

variable {y : (T c.1).Pt} (core : y.Core)
include core

open Polynomial in
theorem exists_polys (P : Probe y) : ∃ φ : R.M.A →+* Polynomial P.V.A,
    (∀ (f : R.M.Form) (j : ℕ), (φ f.val).coeff j = P.q ((𝒦.chart c.2).coeff (f.deg.2 c + j) (L.val f.val))) ∧
    (∀ f, (φ f).eval 0 = (L.map.comp P.j).ring f) ∧ ∀ f, (φ f).eval 1 = (L.out.comp (P.toSec core (𝒦.chart c.2))).ring f := by
  obtain ⟨φ, h⟩ := exists_poly R.M.deg (((mapSeries P.q.toRingHom).comp (𝒦.chart c.2).series).comp L.val.toRingHom)
    ((Pi.evalAddMonoidHom (fun _ => ℤ) c).comp (.snd X.G (𝒦.Sites → ℤ)))
    (fun g f h n l => (congrArg P.q (Chart.mem_fil.1 (L.val_fil ⟨g, f, h⟩) n l)).trans (map_zero _)) fun g f h => P.exists_bound core _ (L.val_mem ⟨g, f, h⟩)
  refine ⟨φ, fun f => (h _ _ f.mem).1, R.M.O.induction (fun g f m => ?_) (by simp +contextual only [map_add, eval_add, implies_true]),
    R.M.O.induction (fun g f m => (h g f m).2.trans (P.toSec_ring core _ (L.val_mem ⟨g, f, m⟩)).symm) (by simp +contextual only [map_add, eval_add, implies_true])⟩
  rw [← coeff_zero_eq_eval_zero, (h g f m).1, Nat.cast_zero, add_zero]
  exact ((P.j_ring _).trans (congrArg P.q (L.lead_eq ⟨g, f, m⟩))).symm

theorem exists_family (P : Probe y) : ∃ F : Map (line P.V) R.M, F.comp (evalAt P.V 0) = L.map.comp P.j ∧
    F.comp (evalAt P.V 1) = L.out.comp (P.toSec core (𝒦.chart c.2)) ∧ ∀ s : X.Form, s.val ∈ C.I → F.ring (R.ring s.val) = 0 := by
  obtain ⟨φ, co, zero, one⟩ := L.exists_polys core P
  let ι := P.V.polyMap fun _ : Unit => 0
  let t := P.V.polyVar (fun _ : Unit => 0) ()
  let F := (Polynomial.eval₂RingHom ι.ring t.val).comp φ
  have mem (f : R.M.Form) : F f.val ∈ (line P.V).deg (P.e.deg ((𝒦.chart c.2).deg f.deg.1)) := Set.mem_of_eq_of_mem Polynomial.eval₂_eq_sum <|
    sum_mem (S := (line P.V).deg _) fun j _ => (line P.V).mul_mem (ι.map_mem (Set.mem_of_eq_of_mem ((co f j).trans (P.j_ring _).symm)
      (P.j.map_mem (Chart.coeff_mem _ (L.val_mem f) _)))) ((line P.V).pow_mem t.mem j) ((add_eq_left.2 (nsmul_zero j)).trans (P.j_deg _))
  have ev (r : k) f : (evalAt P.V r).ring (F f) = (φ f).eval (algebraMap k _ r) := (Polynomial.hom_eval₂ ..).trans
    (congrArg₂ (Polynomial.eval₂ · · (φ f)) (RingHom.ext fun _ => MvPolynomial.eval₂Hom_C ..) (MvPolynomial.eval₂Hom_X' ..))
  have rel {K : Type} [Field K] (κ : P.V.A →+* K) (r : K) (h : ¬ P.V.irr ≤ RingHom.ker κ) : ¬ R.M.irr ≤ RingHom.ker ((Polynomial.eval₂RingHom κ r).comp φ) := fun l => by
    have key (f : Map P.V R.M) (κ : P.V.A →+* K) (l : ∀ s : R.M.Form, s.val ∈ R.M.irr → κ (f.ring s.val) = 0) : P.V.irr ≤ RingHom.ker κ :=
      f.irr_le.trans ((RingHom.ker_isPrime κ).radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (le_of_forms l)))
    obtain rfl | ne := eq_or_ne r 0
    · exact h (key (L.map.comp P.j) κ fun s m => by rw [← zero, ← Polynomial.eval₂_at_apply, map_zero]; exact l m)
    obtain ⟨Ψ, e⟩ := P.scale κ ne
    have z := key (L.out.comp (P.toSec core (𝒦.chart c.2))) Ψ fun s m => by
      rw [← one, ← mul_zero (r ^ s.deg.2 c), ← show (φ s.val).eval₂ κ r = 0 from l m]
      simp only [Polynomial.eval_eq_sum_range, Polynomial.eval₂_eq_sum_range, one_pow, mul_one, map_sum, Finset.mul_sum, co, e _ _ (Chart.coeff_mem _ (L.val_mem s) _),
        zpow_add₀ ne, zpow_natCast]
      exact Finset.sum_congr rfl fun _ _ => by ring
    refine h (P.e.irr_le.trans ((RingHom.ker_isPrime κ).radical_le_iff.2 (Ideal.map_le_iff_le_comap.2 (le_of_forms (X := (T c.1).stack) (I := (T c.1).stack.irr) fun s m => ?_))))
    exact (congrArg κ (P.e_ring _)).trans ((mul_eq_zero.1 ((e _ _ (Cone.toSec_mem s.mem)).symm.trans (P.e_ring _ ▸ z (P.irr _ m)))).resolve_left (zpow_ne_zero _ ne))
  refine ⟨⟨F, (P.e.deg.comp (𝒦.chart c.2).deg).comp (.fst X.G (𝒦.Sites → ℤ)), fun h => mem ⟨_, _, h⟩, irr_le_of_points F (fun s => ⟨_, mem s⟩) fun w l => ?_⟩,
    Map.ext (RingHom.ext fun f => (ev 0 f).trans (by rw [map_zero, zero])) (AddMonoidHom.ext fun g => (P.j_deg (L.map.deg g)).symm),
    Map.ext (RingHom.ext fun f => (ev 1 f).trans (by rw [map_one, one])) (AddMonoidHom.ext fun g => (P.toSec_deg core _ g.1).symm), fun s m => ?_⟩
  · let κ := algebraMap (line P.V).A w.ideal.ResidueField
    exact rel (κ.comp ι.ring) (κ t.val) (fun l => ι.irr_not_le w fun _ m => (Ideal.algebraMap_residueField_eq_zero (I := w.ideal)).1 (l m))
      fun f m => (Polynomial.hom_eval₂ ..).symm.trans (Ideal.algebraMap_residueField_eq_zero.2 (l m))
  refine (congrArg (Polynomial.eval₂RingHom ι.ring t.val) (Polynomial.ext (q := 0) fun j => (co ⟨_, _, R.map_mem s.mem⟩ j).trans (P.ker.2 ?_))).trans (map_zero _)
  rw [L.val_ring]
  exact ((𝒦.chart c.2).mem_van_iff core (Sat.of_mem s.mem)).1 (Sat.of_mem_one.2 (𝒦.core_subset c.2 ⟨_, core, rfl⟩ m)) _

variable [IsAlgClosed k] [X.Projective] [X.Integral] [C.Smooth]

theorem degree_sheaf {w : R.M.Point} (o : R.Over w x) : (T c.1).degree y.up (moduleKClass _ (L.map.pull w.sheaf)) = chi ((𝒦.chart c.2).pt y.base) x.sheaf := by
  obtain ⟨P⟩ : Nonempty (Probe y) := inferInstance
  obtain ⟨F, zero, one, ker⟩ := L.exists_family core P
  obtain ⟨model, h⟩ := sat_measure (B := ℤ) (θ := (1 : X.Form)) one_ne_zero
  have add := isAdditive_chi (y := (𝒦.chart c.2).pt y.base) fun x l => Covering.Smooth.out x (mem_zeros_of_le (𝒦.core_subset c.2 ⟨_, core, rfl⟩) l)
  obtain ⟨μ, meas, eq⟩ := h _ add fun V _ d => chi_eq_zero fun x _ => Set.disjoint_left.1 d x.ideal.one_notMem
  have coker (V : R.M.Mod) [Module.Finite R.M.A V] : (T c.1).degree y.up (L.cls (Mod.coker (V.mul (R.form c)))) = (T c.1).degree y.up (moduleKClass _ (L.map.pull V)) := by
    rw [cls_coker]; exact Cone.degree_twist (Cone.mem_core.1 core) _ _
  rw [← coker, ← Stack.special_sheaf (s := R.form c) L.additive (o.off c), ← eq _ inferInstance, ← meas.of_like .of_finite .of_finite (L.like_out o)]
  refine eq_of_flat (Covering.Smooth.out (C := Glue.covering R)) ((Stack.isAdditive_special (s := R.form c) L.additive).map ((T c.1).degree y.up))
    ((meas.pull L.immersion_out.flatOn).map (Int.castAddHom ℂ)) (fun V _ flat => ?_) w.sheaf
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
  have null : R.M.Null (Mod.ker (V.mul (R.form c))) := (Mod.null_iff _).2 <| Set.eq_empty_of_forall_notMem fun _ m =>
    Set.disjoint_left.1 (injOn_iff_disjoint.1 (injOn_smul flat (mul_right_injective₀ (R.t_ne c))))
      ((Glue.covering_Z R).ge (.inl ⟨c, (Stack.on_ker_mul (V := V) .of_finite (R.form c)).2 m⟩)) m
  rw [Stack.special, L.additive.null null, sub_zero, coker, degree_moduleKClass core P .of_finite (fibre zero).1, (fibre zero).2, meas.of_isoOn .of_finite u i, eq N fin, chi,
    altSum_of_flat imm.toCut (onto_toCut imm (P.onto_toBase core _)) (f := satMap 1) (j := P.toSec core (𝒦.chart c.2)) (Map.cutMap_toCut ..).symm (immersion_sat _).flatOn
      ((i.mono (Set.subset_univ _)).flatOn_iff.2 (fibre one).1), Mod.euler_congr (Map.pullMap _ u) (i.pull _), (fibre one).2]
  rfl

theorem chi_initial (L : Leads R c) (x : X.Point) : chi ((𝒦.chart c.2).pt y.base) x.sheaf = chi y.base ((T c.1).B.O.quot ((𝒦.chart c.2).initial x)) := by
  obtain ⟨w, o⟩ := G.out.up x
  have := L.degree_sheaf core o
  rw [L.moduleKClass_initial o, Cone.degree_of (Cone.mem_core.1 core) .of_finite] at this
  have e := Ideal.map_id ((𝒦.chart c.2).initial x)
  exact (Int.cast_injective this).symm.trans ((Stack.like_pull_quot (T c.1).forget ((𝒦.chart c.2).initial x) ((𝒦.chart c.2).initial x) e.le
    fun v _ m => ⟨1, v.ideal.one_notMem, Ideal.mul_mem_left _ _ (e.ge m)⟩).symm.apply_eq (Cone.isAdditive_chi _) (.of_finite (Set.subset_univ _))).symm

variable [Fact (ringChar k).Prime]

theorem moduleKClass_core {w : R.M.Point} (o : R.Over w ((𝒦.chart c.2).pt y.base)) : moduleKClass _ (L.map.pull w.sheaf) = KGroup.of _ y.up.sheaf := by
  obtain ⟨v, rfl⟩ := ptOf_surjective y
  refine L.moduleKClass_sheaf o _ v.ideal (Ideal.span_le.2 ?_) (fun z d u h m => ?_) fun a => (satMap _).mem_pt a.mem
  · rintro _ ⟨g, n, f, h, m, -, rfl⟩
    exact mem_ptOf.1 (((𝒦.chart c.2).mem_van_iff core h).1 m n)
  obtain ⟨g, n, b, hb, nb⟩ := L.ample z d.1
  have hu : b * u ∈ (T c.1).sec ((𝒦.chart c.2).deg g, n + d.2) := mul_mem_deg_of_add_eq hb h (by ext <;> simp)
  obtain ⟨N, pos, big⟩ : ∃ N : ℕ, 0 < N ∧ n + d.2 < (T c.1).low ((𝒦.chart c.2).deg g) + N := ⟨(n + d.2 - (T c.1).low ((𝒦.chart c.2).deg g)).toNat + 1, by omega⟩
  obtain ⟨j, H⟩ := (𝒦.eventually_jet c.2 g N).exists
  obtain ⟨f, hf, e⟩ := H _ (Cone.germ_mem hu)
  have deg : (𝒦.chart c.2).deg (g + j • 𝒦.L c.1) = (𝒦.chart c.2).deg g := by simp [𝒦.near]
  refine ⟨b, nb, Ideal.subset_span ⟨_, n + d.2, f, hf, ?_, Chart.lead_of_jet hf (deg ▸ hu) e (by rw [deg]; nlinarith [(T c.1).unit_pos])⟩⟩
  rw [(𝒦.chart c.2).mem_van core hf, Cone.value_congr core e, Cone.value_germ]
  exact Ideal.mul_mem_left _ _ (mem_ptOf.2 m)

omit core in
def special : R.Special c where
  cls := L.cls
  additive := L.additive
  twist := L.cls_twist
  span := L.span_cls
  universal := L.universal
  core {y _} h o := L.cls_coker.trans (congrArg _ (L.moduleKClass_core (y := ⟨y, Cone.unitForm_notMem (y := (T c.1).point y) (Cone.mem_core.2 h)⟩) (Cone.mem_core.2 h) o))
  degree {y _ _} m o := by
    have h := (T c.1).memIdealOfMemInvariantSubvarieties m
    rw [cls_coker]
    exact (Cone.degree_twist h _ _).trans (L.degree_sheaf (y := ⟨y, Cone.unitForm_notMem (y := (T c.1).point y) (Cone.mem_core.2 h)⟩) (Cone.mem_core.2 h) o)

end Leads
end ArthurParameters.Cut.Special
