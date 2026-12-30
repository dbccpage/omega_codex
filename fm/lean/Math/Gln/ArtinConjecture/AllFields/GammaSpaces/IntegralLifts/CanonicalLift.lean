import Gln.ArtinConjecture.AllFields.GammaSpaces.IntegralLifts.WittChains
import Gln.ArtinConjecture.AllFields.SphereSpectrum.SphericalMaps.KanFamilyHomotopyColimit
open CategoryTheory
noncomputable section
set_option backward.isDefEq.respectTransparency false
namespace ArtinAllFields.GammaSpaceModel
open Ch ArtinAllFields.SphereSpectrum
namespace IntegralLifts
open ArtinSoluble.Z.K (cob_cons)
variable {p j m : ℕ} {J V M N : Type} [SmallCategory J] [AddCommGroup M] [AddCommGroup N] {A : J → Type} [∀ i, AddCommGroup (A i)] [∀ i, Mean p (A i)]

theorem hom_cob_map (f : M →+ N) (π : V → V) (s : List V) : ∀ {c : List V → M} {c' : List V → N},
    (∀ t ⊆ s, t.length + 1 = s.length → f (c t) = c' (t.map π)) → f (cob c s) = cob c' (s.map π) := by
  induction s with
  | nil => simp
  | cons v s ih =>
    intro c c' h
    rw [List.map_cons, cob_cons, cob_cons, map_sub, h s (by simp) rfl]
    exact congrArg _ (ih fun t l e => h _ (List.cons_subset_cons v l) (by simpa))

theorem hom_cob (f : M →+ N) {s : List V} {c : List V → M} (c' : List V → N) (h : ∀ t ⊆ s, t.length + 1 = s.length → f (c t) = c' t) :
    f (cob c s) = cob c' s := by simpa only [List.map_id] using hom_cob_map f id s (c := c) (c' := c') (by simpa only [List.map_id])

theorem teich_cob {B : Type} [AddCommGroup B] [Mean p B] {S Z : Set B} (s : List V) : ∀ η : List V → B → M,
    (∀ t ⊆ s, IsTeich p j S Z (η t)) → IsTeich p j S Z fun a => cob (η · a) s := by
  induction s with
  | nil => exact fun _ _ => by simpa using .zero
  | cons v s ih =>
    intro η h
    simp only [cob_cons]
    exact (h s (by simp)).sub (ih (fun t => η (v :: t)) fun t l => h _ (List.cons_subset_cons v l))

variable (j) (F : Fam p V A)

structure TeichCo (E : Cx m J) (η : ∀ i, List V → A i → E.M i) : Prop where
  nil : ∀ i a, η i [] a = 0
  teich : ∀ i s, s ≠ [] → IsTeich p j (F.sub i s) (F.null i s) (η i s)
  deg : ∀ i s, ∀ a ∈ F.sub i s, η i s a ∈ DifferentialGrading.X (s.length - 1)
  nat : ∀ {i k} (φ : i ⟶ k) s, s ≠ [] → ∀ a ∈ F.sub i s, η k (s.map (F.act φ)) (F.map φ a) = E.map φ (η i s a)
  closed : ∀ i s, s ≠ [] → ∀ a ∈ F.sub i s, d (η i s a) = cob (η i · a) s

variable [hp : Fact p.Prime] [∀ i, Module (ZMod p) (A i)]

theorem teichCo_of : TeichCo j F F.cx F.of where
  nil := by simp
  teich i s _ := ⟨fun a u b v => (Fam.of_add (F := F) (s := s) u v).trans (binom_char (F.of i s) a b).symm, fun _ u _ v z => Fam.of_eq (F := F) (s := s) u v z⟩
  deg i _ _ _ := Sys.of_mem (Φ := F.sys i) (by simp)
  nat φ _ _ _ m := (Fam.push_of φ m).symm
  closed _ _ _ _ m := Fam.d_of m

abbrev StarWittSum (x : F.El) : Type := WittVectorSum p j (F.star.sub x) (F.star.null x)

namespace StarWittSum
variable {j F} {x y : F.El} {s t : List V} {a : A x.j}

theorem anti (h : t ⊆ s) : F.star.sub x s ≤ F.star.sub x t := F.sub_anti _ (by simp [x.ne]) (by simp [h])

theorem act_mem (φ : x ⟶ y) (h : a ∈ F.star.sub x s) : F.map φ.1 a ∈ F.star.sub y (s.map (F.act φ.1)) :=
  F.sub_anti _ (by simp [y.ne]) (by simp [φ.2]) (F.sub_act φ.1 _ (by simp [x.ne]) a h)

theorem teich (h : x.l ++ t ⊆ x.l ++ s) : IsTeich p j (F.star.sub x s) (F.star.null x s) (WittVectorSum.of t : _ → StarWittSum j F x) :=
  (WittVectorSum.isTeich t).mono (F.sub_anti _ (by simp [x.ne]) h) (F.null_anti _ (by simp [x.ne]) h)

theorem desc (z : ∀ x : M, p ^ j • x = 0) (η : List V → A x.j → M) (h : ∀ s, IsTeich p j (F.star.sub x s) (F.star.null x s) (η s)) :
    ∃ f : StarWittSum j F x →+ M, ∀ s, ∀ a ∈ F.star.sub x s, f (.of s a) = η s a := WittVectorSum.exists_desc (fun s => (F.pair x.j (x.l ++ s) (by simp [x.ne])).1) z η h

variable (j F)

theorem exists_diagram_stableCategory : ∃ Y : Dg (StarWittSum j F), ∀ {x y} (φ : x ⟶ y) s, ∀ a ∈ F.star.sub x s, Y.map φ (.of s a) = .of (s.map (F.act φ.1)) (F.map φ.1 a) := by
  have k (x y : F.El) (φ : x ⟶ y) := desc (x := x) (M := StarWittSum j F y) WittVectorSum.tors (fun s a => .of (s.map (F.act φ.1)) (F.map φ.1 a)) fun s =>
    ⟨fun a u b v => by rw [binom_comp (F.isMean φ.1), map_add]; exact (WittVectorSum.isTeich _).1 _ (act_mem φ u) _ (act_mem φ v),
      fun a u b v z => (WittVectorSum.isTeich _).2 _ (act_mem φ u) _ (act_mem φ v) (by
        rw [← map_sub]; exact F.null_anti _ (by simp [y.ne]) (by simp [φ.2]) (F.null_act φ.1 _ (by simp [x.ne]) _ (sub_mem u v) z))⟩
  choose f h using k
  refine ⟨⟨f _ _, fun x => WittVectorSum.ext _ (.id _) fun s a m => ?_, fun φ ψ => WittVectorSum.ext _ ((f _ _ ψ).comp (f _ _ φ)) fun s a m => ?_⟩, h _ _⟩
  · exact (h _ _ _ s a m).trans (congrArg₂ WittVectorSum.of (F.list_id _ s) (F.map_id _ a))
  · rw [AddMonoidHom.comp_apply, h _ _ _ s a m, h _ _ _ s a m, h _ _ _ _ _ (act_mem φ m)]
    exact congrArg₂ WittVectorSum.of (F.list_comp _ _ s) (F.map_comp _ _ a)

def dg : Dg (StarWittSum j F) := (exists_diagram_stableCategory j F).choose

theorem exists_bd (x) : ∃ f : StarWittSum j F x →+ StarWittSum j F x, ∀ s, ∀ a ∈ F.star.sub x s, f (.of s a) = cob (WittVectorSum.of · a) s :=
  desc WittVectorSum.tors _ fun s => teich_cob s _ fun t l => teich (by simp [l])

def bd (x) : StarWittSum j F x →+ StarWittSum j F x := (exists_bd j F x).choose

def gr (x) (n : ℤ) : AddSubgroup (StarWittSum j F x) := .closure {z | ∃ s, ∃ a ∈ F.star.sub x s, s.length = n ∧ .of s a = z}

variable {j F}

theorem map_of (φ : x ⟶ y) (h : a ∈ F.star.sub x s) : (dg j F).map φ (.of s a) = .of (s.map (F.act φ.1)) (F.map φ.1 a) := (exists_diagram_stableCategory j F).choose_spec φ s a h

theorem bd_of (h : a ∈ F.star.sub x s) : bd j F x (.of s a) = cob (WittVectorSum.of · a) s := (exists_bd j F x).choose_spec s a h

theorem of_mem {n : ℤ} (h : a ∈ F.star.sub x s) (l : s.length = n) : .of s a ∈ gr j F x n := AddSubgroup.subset_closure ⟨s, a, h, l, rfl⟩

theorem gr_le {n z} (m : z ∈ gr j F x n) (f : StarWittSum j F x →+ M) (T : AddSubgroup M) (h : ∀ s, ∀ a ∈ F.star.sub x s, s.length = n → f (.of s a) ∈ T) : f z ∈ T :=
  (AddSubgroup.closure_le (T.comap f)).2 (by rintro _ ⟨s, a, m, l, rfl⟩; exact h s a m l) m

theorem gr_zero {z} (m : z ∈ gr j F x 0) (f : StarWittSum j F x →+ M) (h : ∀ a ∈ F.star.sub x [], f (.of [] a) = 0) : f z = 0 :=
  gr_le m f ⊥ fun s a m l => by
    obtain rfl : s = [] := by simpa using l
    exact h a m

theorem map_bd (φ : x ⟶ y) : ∀ z, (dg j F).map φ (bd j F x z) = bd j F y ((dg j F).map φ z) :=
  WittVectorSum.ext (((dg j F).map φ).comp (bd j F x)) ((bd j F y).comp ((dg j F).map φ)) fun s a m => by
    simp only [AddMonoidHom.comp_apply, bd_of m, map_of φ m, bd_of (act_mem φ m)]
    exact hom_cob_map _ _ s fun t l _ => map_of φ (anti l m)

theorem exact {n z} (m : z ∈ gr j F x n) (c : bd j F x z = 0) : ∃ w ∈ gr j F x (n + 1), bd j F x w = z := by
  obtain ⟨v, hv⟩ := List.exists_mem_of_ne_nil _ x.ne
  have le {s} : F.star.sub x s ≤ F.star.sub x (v :: s) := F.sub_anti _ (by simp) (by simp [hv])
  obtain ⟨f, h⟩ := desc (x := x) (M := StarWittSum j F x) WittVectorSum.tors (fun s => .of (v :: s)) fun s => teich (by simp [hv])
  refine ⟨f z, gr_le m f _ fun s a m l => h s a m ▸ of_mem (le m) (by simpa), ?_⟩
  refine (WittVectorSum.ext ((bd j F x).comp f) (.id _ - f.comp (bd j F x)) (fun s a m => ?_) z).trans (by simp [c])
  simp only [AddMonoidHom.comp_apply, AddMonoidHom.sub_apply, h s a m, bd_of m, bd_of (le m), cob_cons]
  exact congrArg (_ - ·) (hom_cob f _ fun t l _ => h t a (anti l m)).symm

variable (F) in
theorem exists_stalk (n : j ≠ 0) (x) : ∃ (τ : (F.at x).Q → StarWittSum j F x) (ρ : StarWittSum j F x →+ (F.at x).Q), (∀ a b, τ (a + b) = binom p j a b τ) ∧
    (∀ a ∈ F.star.sub x [], τ ((F.at x).germ a) = .of [] a) ∧ ∀ s, ∀ a ∈ F.star.sub x s, ρ (.of s a) = if s.length = 0 then (F.at x).germ a else 0 := by
  have t : IsTeich p j (F.sub x.j x.l) (F.null x.j x.l) (WittVectorSum.of [] : _ → StarWittSum j F x) := (WittVectorSum.isTeich []).mono (by simp) (by simp)
  have e (a m) := t.2 _ ((F.at x).rep_mem ((F.at x).germ a)) a m (((F.at x).germ_eq ((F.at x).rep_mem _) m).1 (by simp))
  obtain ⟨ρ, h⟩ := desc (F := F) (x := x) (tors_of_char n) (fun s a => if s.length = 0 then (F.at x).germ a else 0) fun s =>
    ⟨fun a _ b _ => by rw [binom_char]; split <;> simp, fun a u b v z => by
      rw [((F.at x).germ_eq (F.star_left u) (F.star_left v)).2 (F.null_anti _ x.ne (by simp) z)]⟩
  refine ⟨fun q => .of [] ((F.at x).rep q), ρ, fun a b => ?_, fun a m => e a (F.star_left m), h⟩
  simp only [map_add, t.1 _ ((F.at x).rep_mem a) _ ((F.at x).rep_mem b)]
  exact binom_rel (fun a q => a ∈ F.sub x.j x.l ∧ (F.at x).germ a = q) (fun v w k => ⟨(F.at x).1.1 v fun i => (k i).1,
    ((F.at x).germ_mean fun i => (k i).1).trans (congrArg mean (funext fun i => (k i).2))⟩) (fun a q k => k.2 ▸ (e a k.1).symm)
    ⟨(F.at x).rep_mem a, by simp⟩ ⟨(F.at x).rep_mem b, by simp⟩

theorem exists_pair (n : j ≠ 0) {P E : Cx (p ^ j) F.El} (fr : P.Free) (w : ∀ x, P.M x →+ StarWittSum j F x) (ρ : ∀ x, StarWittSum j F x →+ (F.at x).Q)
    (hρ : ∀ x s, ∀ a ∈ F.star.sub x s, ρ x (.of s a) = if s.length = 0 then (F.at x).germ a else 0)
    (nat : ∀ {i k} (φ : i ⟶ k) y, w k (P.map φ y) = (dg j F).map φ (w i y)) (wd : ∀ i y, w i (d y) = 0)
    (deg : ∀ i n, ∀ y ∈ DifferentialGrading.X n, n = 0 ∨ w i y = 0) (mem : ∀ i y, w i y ∈ gr j F i 0) {η} (hη : TeichCo j F.star E η) {N : Cx p F.El}
    (r : ∀ x, E.M x →+ N.M x) (f : ∀ x, F.star.FamilyChains x →+ N.M x) (sq : ∀ x s, s ≠ [] → ∀ a ∈ F.star.sub x s, r x (η x s a) = f x (F.star.of x s a)) :
    ∃ (g : GradedNaturalMap P E 0) (t : GradedNaturalMap P F.star.cx 0), g.CommutesWithDifferential ∧ t.CommutesWithDifferential ∧ (∀ x y, r x (g.f x y) = f x (t.f x y)) ∧ ∀ x y, F.aug x (t.f x y) = ρ x (w x y) := by
  obtain ⟨H, hn, k⟩ := CellRecursion.recurse fr (dg j F) (fun x n y a a' => a ∈ gr j F x (n + 1) ∧ bd j F x a = a' + w x y) (by simp)
    (fun _ _ _ _ _ _ _ _ a b => ⟨add_mem a.1 b.1, by simp only [map_add, a.2, b.2]; abel⟩)
    (fun _ _ φ _ _ _ _ h => ⟨gr_le h.1 _ _ fun s a m l => map_of (j := j) φ m ▸ of_mem (act_mem φ m) (by simpa), by rw [← map_bd, h.2, map_add, nat]⟩)
    fun x n y m a h => exact (add_mem (by simpa using h.1) (by obtain rfl | e := deg x n y m; exacts [mem x y, e ▸ zero_mem _]))
      (by rw [map_add, h.2, wd, gr_zero (mem x y) _ fun a m => by simp [bd_of m]]; simp)
  have hd (x) : ∀ y, bd j F x (H x y) = H x (d y) + w x y :=
    hext ((bd j F x).comp (H x).toAddMonoidHom) ((H x).toAddMonoidHom.comp d + w x) fun n y m => (k x n y m).2
  have key {m} {Y : Cx m F.El} (z : ∀ x (y : Y.M x), p ^ j • y = 0) {η} (h : TeichCo j F.star Y η) : ∃ (g : GradedNaturalMap P Y 0) (u : ∀ x, StarWittSum j F x →+ Y.M x),
      g.CommutesWithDifferential ∧ (∀ x y, g.f x y = u x (H x y)) ∧ ∀ x s, ∀ a ∈ F.star.sub x s, u x (.of s a) = η x s a := by
    choose u e using fun x => desc (z x) (η x) fun s => (eq_or_ne s []).elim (fun e => by rw [e, funext (h.nil x)]; exact .zero) (h.teich x s)
    have a {x y} (φ : x ⟶ y) : ∀ z, u y ((dg j F).map φ z) = Y.map φ (u x z) := WittVectorSum.ext ((u y).comp ((dg j F).map φ)) ((Y.map φ).comp (u x)) fun s a m => by
      simp only [AddMonoidHom.comp_apply, map_of φ m, e _ _ _ m, e _ _ _ (act_mem φ m)]
      exact (eq_or_ne s []).elim (fun e => by simp [e, h.nil]) fun n => h.nat φ s n a m
    have b (x) : ∀ z, d (u x z) = u x (bd j F x z) := WittVectorSum.ext (AddMonoidHom.comp d (u x)) ((u x).comp (bd j F x)) fun s a m => by
      simp only [AddMonoidHom.comp_apply, bd_of m, e _ _ _ m]
      rw [hom_cob (u x) (η x · a) fun t l _ => e x t a (anti l m)]
      exact (eq_or_ne s []).elim (fun e => by simp [e, h.nil]) fun n => h.closed x s n a m
    exact ⟨⟨fun x => (u x).comp (H x).toAddMonoidHom, fun x n y m => gr_le (k x n y m).1 (u x) _ fun s a m l => e x s a m ▸ FreeDiagramCells.mem_cast (h.deg x s a m),
      by simp [hn, a]⟩, u, fun x y => by simp [b, hd, gr_zero (mem x y) (u x) fun a m => (e x _ a m).trans (h.nil x a)], fun _ _ => rfl, e⟩
  obtain ⟨g, u, cg, eg, hu⟩ := key (fun _ => ZModModule.char_nsmul_eq_zero _) hη
  obtain ⟨t, v, ct, et, hv⟩ := key (Y := F.star.cx) (η := F.star.of) (fun _ => tors_of_char n) (teichCo_of j F.star)
  refine ⟨g, t, cg, ct, fun x y => ?_, fun x y => ?_⟩
  · rw [eg, et]
    refine WittVectorSum.ext ((r x).comp (u x)) ((f x).comp (v x)) (fun s a m => ?_) _
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hu _ _ _ m, hv _ _ _ m]
    exact (eq_or_ne s []).elim (fun e => by simp [e, hη.nil]) fun n => sq x s n a m
  have a : ∀ z, F.aug x (v x z) = ρ x (bd j F x z) := WittVectorSum.ext ((F.aug x).toAddMonoidHom.comp (v x)) ((ρ x).comp (bd j F x)) fun s a m => by
    rw [AddMonoidHom.comp_apply, AddMonoidHom.comp_apply, hv _ _ _ m, bd_of m]
    refine (F.aug_of m).trans ?_
    split_ifs with l
    · obtain ⟨v, rfl⟩ := List.length_eq_one_iff.1 l
      simp [cob_cons, hρ x [] a (anti (List.nil_subset _) m)]
    · rw [hom_cob (ρ x) (fun _ => 0) fun t le e => (hρ x t a (anti le m)).trans (if_neg (by omega))]
      exact hom_cob (0 : ℤ →+ (F.at x).Q) (c := 0) _ fun _ _ _ => rfl
  have b : ∀ y, ρ x (H x y) = 0 := hext ((ρ x).comp (H x).toAddMonoidHom) 0 fun n y m => by
    obtain l | l := lt_or_ge n 0
    · simp [show y = 0 from ((P.isDG x).neg n l).le m]
    · exact gr_le (k x n y m).1 (ρ x) ⊥ fun s a m e => (hρ x s a m).trans (if_neg (by omega))
  rw [et, a, hd, map_add, b, zero_add]

end StarWittSum
variable {j F}

theorem int_star {a : GammaLift F.star.cx} (sph : GSph a (sphericalWittLift F.stalks.means) 0 fun x => F.aug x) {E : Cx (p ^ j) F.El} {N : Cx p F.El} {r η} {f : ∀ x, F.star.FamilyChains x → N.M x}
    (hr : SphereSpectrum.Pat.IsRed E N r) (hf : IsMap (𝟭 _) F.star.cx N 0 f) (hη : TeichCo j F.star E η)
    (sq : ∀ x s, s ≠ [] → ∀ a ∈ F.star.sub x s, r x (η x s a) = f x (F.star.of x s a)) : GammaIntegralModel a E N r f := by
  obtain ⟨B, t, c, ht, q, -⟩ := exists_model a
  refine .of_model hr hf ht q fun σ => ?_
  have n : j ≠ 0 := by rintro rfl; exact not_nontrivial (ZMod 1) σ.domain_nontrivial
  choose τ ρ add hτ hρ using StarWittSum.exists_stalk F n
  have ind (x) {P : (F.at x).Q → Prop} (h : ∀ a ∈ F.star.sub x [], P ((F.at x).germ a)) (q) : P q :=
    let ⟨a, m, e⟩ := (F.at x).surj q; e ▸ h a (by simpa)
  obtain ⟨w, h₁, h₂, h₃, h₄, h₅⟩ := witt_lifts n σ F.stalks (StarWittSum.dg j F) (fun _ => WittVectorSum.tors) τ ρ (StarWittSum.gr j F · 0) add
    (fun φ => ind _ fun a m => by rw [F.stalks_map φ (F.star_left m), hτ _ a m, StarWittSum.map_of φ m]; exact hτ _ _ (StarWittSum.act_mem φ m))
    (fun x => ind x fun a m => by rw [hτ x a m, hρ x _ a m]; rfl) (fun x => ind x fun a m => by rw [hτ x a m]; exact StarWittSum.of_mem m rfl) c (ht.comp sph)
  obtain ⟨g, v, cg, cv, e, av⟩ := StarWittSum.exists_pair n (c _) w ρ hρ h₁ h₂ h₃ h₄ hη r (GradedNaturalMap.ofNat hf.1).f sq
  have R := red_red σ B
  obtain ⟨k, hk⟩ := R.desc v
  have ck : k.CommutesWithDifferential := fun i => (R.surj i).forall.2 fun x => by rw [R.ch, hk, hk, cv]
  refine Lifts.null t (fun i => k.f i) R (red_of hr) (c _) hf (null_over (c _) (complexHomMk ht.isMap) (complexHomMk ck.isMap) (complexHomMk F.aug_isMap) F.augmentation_quasiIso₂ ?_)
    ⟨g, cg, fun i x => (e i x).trans (congrArg (f i) (hk i x).symm)⟩
  exact congrArg (cxD p _).map (complexHomMk_ext fun i => (R.surj i).forall.2 fun x => ((congrArg (F.aug i) (hk i x)).trans ((av i x).trans (h₅ i x))).symm)

theorem TeichCo.star {E : Cx m J} {η} (h : TeichCo j F E η) : TeichCo j F.star (E.comap F.pr) fun x => η x.j :=
  ⟨fun _ => h.nil _, fun x s n => (h.teich _ s n).mono (fun _ => F.star_right n) (F.null_anti _ n (by simp)),
    fun x s a m => (eq_or_ne s []).elim (fun e => by simp [e, h.nil]) fun n => h.deg _ s a (F.star_right n m),
    fun φ s n a m => h.nat φ.1 s n a (F.star_right n m), fun _ s n a m => h.closed _ s n a (F.star_right n m)⟩

theorem int_fam {a : GammaLift F.star.cx} {b : GammaLift F.cx} (sph : GSph a (sphericalWittLift F.stalks.means) 0 fun x => F.aug x) (inc : GSph a (b.comap F.pr) 0 fun x => F.inc x)
    {E : Cx (p ^ j) J} {N : Cx p J} {r η} {f : ∀ i, F.FamilyChains i → N.M i} (hr : SphereSpectrum.Pat.IsRed E N r) (hf : IsMap (𝟭 _) F.cx N 0 f) (hη : TeichCo j F E η)
    (sq : ∀ i s, s ≠ [] → ∀ a ∈ F.sub i s, r i (η i s a) = f i (F.of i s a)) : GammaIntegralModel b E N r f :=
  .of_univ hr hf inc (univ_of_isKan F.isKan_inc N) <| int_star sph (isRed_comap hr _) (complexHomMk inc.isMap ≫ (comapF p F.pr).map (complexHomMk hf)).2 hη.star
    fun x s n a m => (sq x.j s n a (F.star_right n m)).trans (congrArg (f x.j) (F.inc_of m).symm)

end IntegralLifts
end ArtinAllFields.GammaSpaceModel
