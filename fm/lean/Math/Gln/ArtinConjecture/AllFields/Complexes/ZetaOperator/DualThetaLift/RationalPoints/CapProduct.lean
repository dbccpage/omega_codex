import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.DualThetaLift.RationalPoints.Density
noncomputable section
open scoped Classical
namespace ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
open Ch ArtinAllFields.Cx Lc Topology
open scoped Matrix
variable {p n : ℕ} [Fact p.Prime] {K R G I : Type} [Field K] [NumberField K] [CommRing R] [Group G] {X : Side p K} {S : Set (Pl K)}
variable [Algebra ℤ_[p] R]
open ArtinSoluble.Z.K (map_cob cob_map cob_congr cob_zero)

variable (n R X) in
abbrev kroneckerSite := Kron.aff (Fin n) X.P ((Units.coeHom R).comp ((eps p X.P R).comp princ))

variable {c c' b : List (Kron.Vx K (Fin n)) → Set (Fin n → Af K) → R}

def kroneckerVertexAction (t : Kron.Rat K (Fin n)) (m : GeneralLinearOver K n × GeneralLinearOver K 1) (v : Kron.Vx K (Fin n)) : Kron.Vx K (Fin n) :=
  (Kron.actVx (AmalgamFibre.onW m) v.1, t + AmalgamFibre.onRat m v.2)

theorem integ_kroneckerVertexAction (h : (kroneckerSite n R X).IsCochain c) {s} (al : (kroneckerSite n R X).allowed s) {t m} {f f' : _ → R} (sc : IsSch .univ f)
    (e : ∀ y, f' (Kron.pt X.P t + Kron.act X.P (AmalgamFibre.onW m) y) = eps p X.P R (princ (AmalgamFibre.onW m).det) * f y) :
    integ (c (s.map (kroneckerVertexAction t m))) f' = integ (c s) f := by
  let E := (Kron.actHomeo X.P (AmalgamFibre.onW m)).trans (.addLeft (Kron.pt X.P t))
  have k (U) (u : Kron.IsTest .univ U) : c (s.map (kroneckerVertexAction t m)) (E '' U) = ↑(eps p X.P R (princ (AmalgamFibre.onW m).det))⁻¹ * c s U := by
    have a := h.sym _ (.inr ⟨t, rfl⟩) (s.map (Prod.map (Kron.actVx (AmalgamFibre.onW m)) (Kron.actRat (AmalgamFibre.onW m)))) _
      (List.forall_mem_map.2 fun x a => List.forall_mem_map.2 fun y b => by
        have := (Kron.actRat_mem_along (γ := AmalgamFibre.onW m) ..).2 (al x a y b)
        rwa [Kron.actRat_sub] at this) (u.image (Kron.actHomeo X.P (AmalgamFibre.onW m)) (Set.mapsTo_univ _ _))
    rw [one_mul, List.map_map, Set.image_image] at a
    exact (Units.eq_inv_mul_iff_mul_eq _).2 ((congrArg _ a).trans (h.sym _ (.inl ⟨AmalgamFibre.onW m, rfl⟩) s U al u))
  generalize eps p X.P R (princ (AmalgamFibre.onW m).det) = w at e k
  rw [← integ_image E.surjective, show (fun y => f' (E y)) = fun y => w.1 • f y from funext e, integ_congr (sc.const_smul _) fun U u _ => k U u,
    integ_mul_left (h.dist s al).empty (sc.const_smul _), integ_smul (h.dist s al) sc]
  exact w.inv_mul_cancel_left _

theorem emb_inj {γ δ : GeneralLinearOver K n} (h : (X.emb γ).val = (X.emb δ).val) : γ = δ := by
  have := congrArg Units.val (Function.Involutive.injective X.nat_nat (Units.ext h))
  obtain ⟨v, a, b⟩ := Ring.not_isField_iff_exists_prime.1 (NumberField.RingOfIntegers.not_isField K)
  have i : Nontrivial (Af K) := (ev (⟨v, b, a⟩ : Pl K)).domain_nontrivial
  exact Units.ext (Matrix.map_injective (algebraMap K (Af K)).injective this)

def kv (γ : GeneralLinearOver K n) (x : FlagBorelPoint n K (ShearedFramedSubspace n K) × Bool) : Kron.Vx K (Fin n) :=
  ((AmalgamFibre.onW (bif x.2 then γ⁻¹ * x.1.1.2.g else x.1.1.1.g, x.1.2.1.u), x.1.2.1.E), AmalgamFibre.onRat (γ⁻¹, 1) x.1.2.2 + x.1.2.1.τ)

theorem act_back (γ : GeneralLinearOver K n) (w) : Kron.act X.P (AmalgamFibre.onW (γ⁻¹, 1)) w = w ᵥ* (X.emb γ).val := by simp [act_onW]

theorem shift_emb (γ : GeneralLinearOver K n) (t τ) : shift X t τ (X.emb γ).val = Kron.pt X.P (AmalgamFibre.onRat (γ⁻¹, 1) t + τ) := by
  rw [Kron.pt_add, pt_onRat, act_back, shift]

theorem kv_move_eq_vertexAction {g : Grp n K} (h : g.m.1 = 1) (γ x b) :
    kv γ ((big n R X).move g x, b) = kroneckerVertexAction (AmalgamFibre.onRat (γ⁻¹, 1) g.t + g.τ) (g.γ, g.m.2) (kv (γ * g.γ) (x, b)) := by
  refine Prod.ext (Prod.ext ((congrArg AmalgamFibre.onW (Prod.ext ?_ ?_)).trans (map_mul AmalgamFibre.onW _ _)) rfl) ?_
  · cases b
    · rfl
    · change γ⁻¹ * (g.m.1 * x.1.2.g) = _; simp [h, mul_assoc]
  · rfl
  · have (a b : GeneralLinearOver K n × GeneralLinearOver K 1) (t) : AmalgamFibre.onRat a (AmalgamFibre.onRat b t) = AmalgamFibre.onRat (a.1 * b.1, a.2 * b.2) t := (DFunLike.congr_fun (map_mul AmalgamFibre.onRat a b) t).symm
    simp [kv, kroneckerVertexAction, this, h]; abel

variable {r : List (FlagBorelPoint n K (ShearedFramedSubspace n K) × Bool)} {f : AdelicLatticeSpace p n S × MatrixRowPair n K → R}

theorem kroneckerSite_allowed_map_kv (h : Allowed (r.map (·.1.2))) (γ) : (kroneckerSite n R X).allowed (r.map (kv γ)) :=
  List.forall_mem_map.2 fun x a => List.forall_mem_map.2 fun y b => by
    have m := List.mem_map_of_mem (f := (·.1.2)) b
    have o (m : GeneralLinearOver K n × GeneralLinearOver K 1) (t) : AmalgamFibre.onRat m t = Kron.actRat (AmalgamFibre.onW m) t := rfl
    refine (h _ (List.mem_map_of_mem a) _ m).imp ?_ ?_ <;>
    · rintro (⟨a, b⟩ | e)
      · simp [kv, o, Kron.actRat, a, b]
      · simp [kv, e _ m]

theorem mem_cell_of_mem_supp_kv (ne : r ≠ []) {γ y} (h : y ∈ (kroneckerSite n R X).supp (r.map (kv γ))) : ((X.emb γ).val, y) ∈ (big n R X).cell (r.map (·.1.2)) := fun b e => by
  obtain ⟨x, m⟩ := r.exists_mem_of_ne_nil ne
  have := h _ (List.mem_map_of_mem m)
  have e := List.forall_mem_map.1 e
  refine ⟨_, List.mem_map_of_mem m, ?_⟩
  rw [List.map_map] at this
  rw [shift_emb, Kron.idem_smul_eq_zero]
  cases b
  · exact fun f => this.1 f (List.forall_mem_map.2 fun x m => by simp [kv, e x m])
  · exact fun f => this.2 f (List.forall_mem_map.2 fun x m => by simp [kv, e x m])

variable (X S c r f) in
def cap (z : AdelicLatticeSpace p n S × Mat K n n) : R :=
  if k : Allowed (r.map (·.1.2)) ∧ z ∈ ratPts n X S then integ (c (r.map (kv k.2.choose))) fun y => f (z.1, z.2, y) else 0

theorem cap_on (al : Allowed (r.map (·.1.2))) {z γ} (e : z.2 = (X.emb γ).val) : cap X S c r f z = integ (c (r.map (kv γ))) fun y => f (z.1, z.2, y) := by
  have m : z ∈ ratPts n X S := ⟨γ, e⟩
  rw [cap, dif_pos ⟨al, m⟩, emb_inj (m.choose_spec.symm.trans e)]

theorem cap_off {z} (h : z ∉ ratPts n X S) : cap X S c r f z = 0 := dif_neg (h ·.2)

theorem slice {O} (h : IsSch O f) (m y) : IsSch .univ fun w => f (m, y, w) :=
  ⟨h.smooth.comp_continuous (by fun_prop), .intro (IsCompact.image h.compact continuous_snd.snd) fun w n =>
    by_contra fun z => n ⟨_, subset_tsupport f z, rfl⟩, Set.subset_univ _⟩

theorem cap_zero (hc : (kroneckerSite n R X).IsCochain c) {z} (h : ∀ w, f (z.1, z.2, w) = 0) : cap X S c r f z = 0 := dite_eq_right_iff.2 fun k => by
  rw [funext h, integ_zero (hc.dist _ (kroneckerSite_allowed_map_kv k.1 _)).empty]

theorem cap_diff (h : (kroneckerSite n R X).IsCochain c) (h' : (kroneckerSite n R X).IsCochain c') (hb : (kroneckerSite n R X).IsCochain b)
    (e : ∀ s U, (kroneckerSite n R X).allowed s → Kron.IsTest .univ U → c s U - c' s U = cob (b · U) s) {s} (al : (kroneckerSite n R X).allowed s) {f : _ → R}
    (sc : IsSch .univ f) : integ (c s) f - integ (c' s) f = cob (fun t => integ (b t) f) s := by
  rw [← integ_cob (fun t l => hb.dist t fun x a y b => al x (l a) y (l b)) sc, ← integ_sub_left (h.dist s al).empty (h'.dist s al).empty sc]
  exact integ_congr sc fun U u _ => e s U al u

theorem cap_move (h : (kroneckerSite n R X).IsCochain c) {g : Grp n K} (one : g.m.1 = 1) {O} (sc : IsSch O f) (z) :
    cap X S c (r.map (Prod.map ((big n R X).move g) id)) (((big n R X).sys X S).ρ g f) z = cap X S c r f (latticeMatrixPermAction n X S g.γ⁻¹ z) := by
  have ok := big_system_ok (n := n) (R := R) (X := X)
  have i : Allowed ((r.map (Prod.map ((big n R X).move g) id)).map (·.1.2)) ↔ Allowed (r.map (·.1.2)) := by
    rw [show (r.map (Prod.map ((big n R X).move g) id)).map (·.1.2) = (r.map (·.1.2)).map ((big n R X).act g) by simp only [List.map_map]; rfl]
    exact ⟨fun a => by simpa only [List.map_map, Function.comp_def, ← ok.act_mul, inv_mul_cancel, ok.act_one, big_allowed] using ok.allowed_act g⁻¹ _ a,
      ok.allowed_act g _⟩
  by_cases k : Allowed (r.map (·.1.2)) ∧ z ∈ ratPts n X S; swap
  · rw [cap, cap, dif_neg (by rwa [i]), dif_neg (by rwa [rat_mv])]
  obtain ⟨al, γ, e⟩ := k
  rw [cap_on (i.2 al) e, cap_on al (γ := γ * g.γ) (by rw [latticeMatrixPermAction_apply]; simp [e])]
  refine .trans ?_ (integ_kroneckerVertexAction h (kroneckerSite_allowed_map_kv al _) (t := AmalgamFibre.onRat (γ⁻¹, 1) g.t + g.τ) (m := (g.γ, g.m.2))
    (f' := fun y => ((big n R X).sys X S).ρ g f (z.1, z.2, y)) (slice sc _ _) fun y => congrArg (_ * f ·) ?_)
  · rw [List.map_map, List.map_map]; congr 3; exact funext fun x => kv_move_eq_vertexAction one γ x.1 x.2
  have u (x) : (big n R X).mvPt X S g⁻¹ ((big n R X).mvPt X S g x) = x := by rw [← ok.mvPt_mul, inv_mul_cancel, ok.mvPt_one]
  refine (congrArg _ ?_).trans (u _)
  rw [latticeMatrixPermAction_apply]
  simp [Dat.mvPt, Side.mvMat, one, e, shift_emb, -Matrix.coe_units_inv]

variable {Φ : Sys R G I (AdelicLatticeSpace p n S × MatrixRowPair n K → R)} {q : G → (big n R X).ker} {e : I → FlagBorelPoint n K (ShearedFramedSubspace n K) × Bool}
  (M : Φ.IsMap ((big n R X).cov X S) q (fun i => (e i).1) id) (inv : ∀ γ i, (e (Φ.act γ i)).2 = (e i).2)
include M

theorem cap_cob (h : (kroneckerSite n R X).IsCochain c) (h' : (kroneckerSite n R X).IsCochain c') (hb : (kroneckerSite n R X).IsCochain b)
    (H : ∀ s U, (kroneckerSite n R X).allowed s → Kron.IsTest .univ U → c s U - c' s U = cob (b · U) s) {s t} (l : t ⊆ s) {g} (len : t.length = g + 1) (m : f ∈ Φ.sub s) :
    cap X S c (t.map e) f - cap X S c' (t.map e) f - cob (fun t => cap X S b (t.map e) f) t ∈ (boundedZetaFibre n R X S).null (s.map fun i => (e i).1.1.1) := by
  refine Fn.mem_null.2 (not_imp_comm.1 fun nb => sub_eq_zero.2 (funext fun z => ?_))
  refine .trans ?_ (map_cob (Pi.evalAddMonoidHom (fun _ => R) z) ..).symm
  change cap X S c _ f z - cap X S c' _ f z = cob (fun t => cap X S b (t.map e) f z) t
  obtain rfl | ⟨⟨-, o⟩, sc⟩ := Dat.mem_sub.1 (show f ∈ ((big n R X).sys X S).sub _ from M.sub s (by rintro rfl; simp_all) f m)
  · simp [cap_zero h (f := 0) fun _ => rfl, cap_zero h' (f := 0) fun _ => rfl, cap_zero hb (f := 0) fun _ => rfl, cob_zero]
  by_cases k : z ∈ ratPts n X S; swap
  · simp [cap_off k, cob_zero]
  obtain ⟨γ, k⟩ := k
  simp only [List.map_map] at o
  have al {u} (l : u ⊆ s) : Allowed ((u.map e).map (·.1.2)) := by rw [List.map_map]; exact Allowed.anti (o.resolve_left nb) (List.map_subset _ l)
  rw [cap_on (al l) k, cap_on (al l) k, cap_diff h h' hb H (kroneckerSite_allowed_map_kv (al l) γ) (slice sc _ _), cob_map, cob_map]
  exact cob_congr fun u m _ => (cap_on (al (List.Subset.trans m l)) k).symm

include inv

theorem isCap (h : (kroneckerSite n R X).IsCochain c) (g) : Φ.IsCap (boundedZetaFibre n R X S) (fun γ => (q γ).1.γ) (fun i => (e i).1.1.1) g fun r => cap X S c (r.map e) := by
  have ne {s t : List I} (l : t ⊆ s) (h : t.length = g + 1) : s ≠ [] := by rintro rfl; simp [List.subset_nil.1 l] at h
  have sc {s t : List I} (l : t ⊆ s) (h : t.length = g + 1) {f} (m : f ∈ Φ.sub s) : IsSch ((big n R X).dom p S) f := Dat.isSch (X := X) (M.sub s (ne l h) f m)
  refine ⟨fun γ i => congrArg (·.1.1) (M.act γ i), fun t l => ⟨fun f m f' m' => funext fun z => ?_, fun r f m => funext fun z => ?_⟩,
    fun γ t l f m => funext fun z => .trans ?_ (cap_move h (q γ).2 (sc (List.Subset.refl t) l m) z), fun s t u l f m => Fn.mem_sub.2 ⟨?_, fun z => ?_⟩,
    fun s t u l f m nu => Fn.mem_null.2 (not_imp_comm.1 fun nb => funext fun z => dite_eq_right_iff.2 fun k => ?_)⟩
  · simp only [Pi.add_apply, cap]; split_ifs with k
    exacts [integ_add (h.dist _ (kroneckerSite_allowed_map_kv k.1 _)) (slice (sc (List.Subset.refl t) l m) _ _) (slice (sc (List.Subset.refl t) l m') _ _), by simp]
  · simp only [Pi.smul_apply, cap]; split_ifs with k
    exacts [integ_smul (h.dist _ (kroneckerSite_allowed_map_kv k.1 _)) (slice (sc (List.Subset.refl t) l m) _ _) r, by simp]
  · rw [List.map_map, List.map_map]
    exact congrArg₂ (fun e f => cap X S c (t.map e) f z) (funext fun i => Prod.ext (M.act γ i) (inv γ i)) (M.eqv γ t (ne (List.Subset.refl t) l) f m)
  · obtain ⟨C, a, b, k⟩ := mem_bddOn_of_isSch (sc u l m)
    exact ⟨Prod.map id Prod.fst '' C, Set.image_subset_iff.2 a, b.image (by fun_prop), fun z n => cap_zero h fun w => k _ fun m => n ⟨_, m, rfl⟩⟩
  · have := (((Dat.mem_sub (X := X)).1 (M.sub s (ne u l) f m)).resolve_left fun e => z (funext fun _ => cap_zero h fun _ => congrFun e _)).1.1
    rwa [List.map_map] at this
  · refine integ_eq_zero (slice (sc u l m) _ _) fun U tU le => h.supp _ U (kroneckerSite_allowed_map_kv k.1 _) tU (Set.disjoint_left.2 fun y a b => le a ?_)
    have nt := ne (List.Subset.refl t) l
    have := mem_cell_of_mem_supp_kv (by simpa) b
    rw [← k.2.choose_spec] at this
    exact M.null s (ne u l) f m nu (z.1, z.2, y) ⟨by rwa [List.map_map],
      big_system_ok.mono (by simpa) (by simp only [List.map_map]; exact List.map_subset _ u) this⟩

theorem isCocycle {k} (h : (kroneckerSite n R X).IsCocycle k c) (g) :
    Φ.IsCocycle (boundedZetaFibre n R X S) (fun γ => (q γ).1.γ) (fun i => (e i).1.1.1) g fun r => cap X S c (r.map e) :=
  ⟨isCap M inv h.1 g, fun s t u l f m => by
    simpa only [sub_self, zero_sub, neg_mem_iff] using cap_cob M h.1 h.1 h.1 (fun s U a u => by rw [h.closed s U a u, sub_self]) u l m⟩

end ArtinAllFields.Zeta.DualThetaLift.RationalPointClass
