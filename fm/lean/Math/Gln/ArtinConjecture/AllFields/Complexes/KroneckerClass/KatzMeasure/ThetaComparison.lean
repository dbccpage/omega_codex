import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.SczechRelation
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.KatzMeasure.IteratedPrisms
noncomputable section
namespace ArtinAllFields.Kron.KroneckerKatzMeasure
open Matrix NumberField Filter Topology ArtinSoluble.Z.K.Ad
open ArtinSoluble.Z.K (Af Pl idem cob box CMTypeData Witt psi schwartz coset gauss herm Induces)
local notation:10000 n "!" => Nat.factorial n
open ArtinSoluble.L.Op (IsThetaAdmissible IsForm frac)
open ArtinSoluble.L.Op.Ker (kr sqf isForm_squareForm herm_squareForm)
open ArtinSoluble.Z.K.Katz (bx pe padicEmb_eq_padicEmbHom padicEmbHom_algebraMap)
open ArtinSoluble.Z.K (prism cob_prism cob_cons cob_add cob_mul cob_map cob_apply map_cob cob_congr cob_ofFn exists_ofFn)
variable {E J Γ : Type} [Field E] [NumberField E] [Fintype J] [DecidableEq J] [Group Γ] {O U : Set (J → Af E)} {P : Set (Pl E)}
  {p n : ℕ} [hp : Fact p.Prime] {χ : Eˣ →* Witt p} {μ : Set (Af E) → Witt p} {c : List (LVx E J) → Set (J → Af E) → Witt p} {t : List (J → E)}
  (γ : Γ →* GL J E) (o : Fin n ≃ J)

variable (P t) in
def gen : Set (J → Af E) := punct P ∩ general P {ξ | ξ ∈ t}

theorem test_punct (u : IsTest (gen P t) U) : IsTest (punct P) U := u.mono Set.inter_subset_left

def cut (F : Submodule E (J → E)) (v : LVx E J) : LVx E J := (v.1, F ⊓ v.2)

theorem cut_comm (F G : Submodule E (J → E)) (v) : cut F (cut G v) = cut G (cut F v) := congrArg _ (inf_left_comm ..)

variable (c t) in
def lid (s : List Γ) (U : Set (J → Af E)) : Witt p := simplexCubeProduct (fun ξ => cut (Lin.kr ξ)) (c · U) t (s.map (γ ·, ⊤))

variable (c t) in
def edge (s : List Γ) (U : Set (J → Af E)) : Witt p := simplexCubeProduct (fun ξ => cut (Lin.kr ξ)) (prism (cut ⊥) id (c · U)) t (s.map (γ ·, ⊤))

section
variable (hc : (lin J P χ).IsCocycle n c)
include hc

theorem edge_dist (t s) : IsDist (punct P) (edge c t γ s) :=
  IsDist.congr (m := simplexCubeProduct (fun ξ => cut (Lin.kr ξ)) (prism (cut ⊥) id c) t (s.map (γ ·, ⊤)))
    (show _ ∈ dists (X := J → Af E) (Witt p) (punct P) from simplexCubeProduct_mem _ (fun _ => True) (by simp) (by simp) fun _ _ _ => ArtinSoluble.Z.K.prism_mem fun l _ _ => hc.dist l trivial) fun U _ => by
      change _ = Pi.evalAddMonoidHom (fun _ => Witt p) U (simplexCubeProduct _ _ _ _)
      simp only [map_simplexCubeProduct, ArtinSoluble.Z.K.map_prism]; rfl

theorem edge_sym (u : IsTest (punct P) U) (g t s) :
    edge c t γ s U = χ (γ g).det * edge c (t.map (· ᵥ* (γ g)⁻¹.val)) γ (s.map (g * ·)) (act P (γ g) '' U) := by
  have e : (s.map (g * ·)).map (γ ·, ⊤) = (s.map (γ ·, ⊤)).map (actVx (γ g)) := by
    simp only [List.map_map]; exact List.map_congr_left fun a _ => Prod.ext (γ.map_mul g a) (Lin.latIso (γ g)).map_top.symm
  rw [edge, edge, e, simplexCubeProduct_map (τ' := fun ξ => cut (Lin.kr ξ)) fun ξ v => ?_]
  · change _ = AddMonoidHom.mulLeft (χ (γ g).det) _
    simp only [prism_map (f := actVx (γ g)) (a := cut ⊥) (b := cut ⊥) (by simp [cut, actVx]), map_simplexCubeProduct, ArtinSoluble.Z.K.map_prism]
    congr 2; exact funext fun l => (hc.sym _ ⟨γ g, rfl⟩ l U trivial u).symm
  · exact Prod.ext rfl ((congrArg (· ⊓ Lin.latIso (γ g) v.2) ((Lin.compat J P χ).ker_a (γ g) ξ)).trans ((Lin.latIso (γ g)).map_inf _ _).symm)

theorem edge_cob (u : IsTest (gen P t) U) (s) : cob (edge c · γ s U) t + (-1 : ℤ) ^ t.length • cob (edge c t γ · U) s = lid c t γ s U := by
  have dead {F} (h : ∀ y ∈ U, ∃ ξ, F ≤ Lin.kr ξ ∧ idem Pᶜ * pair ξ y ≠ 0) (s : List (LVx E J)) : c (s.map (cut F)) U = 0 :=
    hc.supp _ U trivial (test_punct u) <| Set.disjoint_left.2 fun y hy k => by
      obtain ⟨ξ, le, ne⟩ := h y hy
      exact ne (k.2 ξ (by simp only [List.forall_mem_map]; exact fun v _ f m => le m.1))
  have := simplexCubeProduct_cob (τ := fun ξ => cut (Lin.kr ξ)) (t := t) (s := s.map (γ ·, ⊤)) (fun _ _ => cut_comm _ _) fun ξ m =>
    prism_map_eq_zero_of_comm (c := (c · U)) (cut_comm ⊥ _) (dead fun y hy => ⟨ξ, le_rfl, (u.3 hy).2.1 ξ m⟩)
  rw [cob_map] at this
  refine this.symm.trans (congrArg (simplexCubeProduct _ · _ _) (funext fun l => ?_))
  rw [cob_prism, dead fun y hy => by simpa using mt (idem_smul_eq_zero Pᶜ y).2 (u.3 hy).1.2,
    show prism (cut ⊥) id (cob (c · U)) l = 0 from ArtinSoluble.Z.K.prism_mem (S := (⊥ : AddSubgroup (Witt p))) fun l _ _ => hc.closed l U trivial (test_punct u)]
  simp

theorem lid_length {s : List Γ} (h : s.length + t.length ≠ n + 1) : lid c t γ s U = 0 :=
  simplexCubeProduct_mem ⊥ (fun _ => True) (by simp) (by simp) fun l e _ => congrFun (hc.deg l (by simpa [e])) U

theorem lid_eq_zero_of_iInf_kr_ne_bot (u : IsTest (gen P t) U) (h : ⨅ ξ ∈ t, Lin.kr ξ ≠ ⊥) (s) : lid c t γ s U = 0 := by
  refine simplexCubeProduct_mem ⊥ (fun v : LVx E J => ⨅ ξ ∈ t, Lin.kr ξ ≤ v.2) (fun ξ m v => le_inf (iInf₂_le ξ m)) (List.forall_mem_map.2 fun _ _ => le_top) fun l _ le =>
    hc.supp _ U trivial (test_punct u) (Set.disjoint_left.2 fun y hy k => ?_)
  obtain ⟨f, m, f0⟩ := (Submodule.ne_bot_iff _).1 h
  obtain ⟨f, m, ne⟩ := (u.3 hy).2.2 _ le_rfl ⟨f, f0, by simpa using m⟩
  exact ne (k.1 f (List.forall_mem_map.2 fun v hv => le v hv (by simpa using m)))

theorem lid_one (ξ : Matrix J J E) (u : IsTest (gen P (.ofFn fun i => ξ (o i))) U) (g) :
    lid c (.ofFn fun i => ξ (o i)) γ [g] U = symbol P χ (cube o c) ξ U := by
  by_cases h : IsUnit ξ
  · have s : U ⊆ (Lin.geom J P χ).gen (Lin.rows o h.unit) := by rw [Lin.gen_eq]; exact fun y m => (u.3 m).2
    have := (Lin.geom J P χ).geom_cube_comp_map_eq_map ((Lin.geom J P χ).raw hc) (fun v => (γ g, v.2)) (.refl _) id (fun _ => rfl) (fun _ => rfl)
      (Lin.length_rows o h.unit) (test_punct u) (by rwa [List.map_id])
    rw [List.map_id, Lin.geom_cube_rows_eq_det_mul_cube o hc _ (test_punct u) s, Lin.Geom.geom_cube_apply, Lin.Geom.cu, cube_eq_simplexCubeProduct] at this
    simp only [List.map_map] at this
    rw [← simplexCubeProduct_map (τ := fun ξ => cut (Lin.kr ξ)) (c := (c · U)) (a := id) (by exact fun _ _ => rfl), List.map_id] at this
    rw [symbol, dif_pos h]; exact this
  obtain ⟨f, f0, k⟩ := exists_mulVec_eq_zero_iff.2 (show ξ.det = 0 by simpa [isUnit_iff_isUnit_det] using h)
  rw [symbol, dif_neg h]
  exact lid_eq_zero_of_iInf_kr_ne_bot γ hc u (fun e => f0 (Lin.iInf_kr_ofFn_eq_bot_iff.1 e f fun i => congrFun k (o i))) _
end

variable (X : CMTypeData E p) (H : Γ → Matrix J J ℂ) (Q : MvPolynomial J ℂ)

def moment₂ (U : Set (J → Af E)) : (Set (J → Af E) → Witt p) →+ ℂ_[p] := .mk' (integ · (U.indicator (poly X Q))) (by simp)

theorem moment_congr_of_isTest (u : IsTest O U) {m m'} (h : ∀ V, IsTest O V → m V = m' V) : moment₂ X Q U m = moment₂ X Q U m' := by
  rw [← sub_eq_zero, ← _root_.map_sub]
  exact integ_zero u (continuous_poly X Q).continuousOn fun V v => sub_eq_zero.2 (h V (v.mono u.3))

def eisensteinListCocycle (l : List ((J → E) ⊕ Γ)) (U : Set (J → Af E)) : ℂ_[p] :=
  if h : l.length = n then eis X (fun j => (l[(o.symm j).1]).elim (sqf (sg X)) H) Q U else 0

theorem eisensteinListCocycle_ofFn (v : Fin n → _) : eisensteinListCocycle o X H Q (.ofFn v) = eis X (fun j => (v (o.symm j)).elim (sqf (sg X)) H) Q := by ext; simp [eisensteinListCocycle]

structure IsWeight (χ : Eˣ →* Witt p) : Prop where
  form : ∀ g, IsForm (sg X) ⊥ (H g)
  herm : ∀ g g' z w, herm (H (g * g')) ((γ g).val.map (sg X) *ᵥ z) ((γ g).val.map (sg X) *ᵥ w) = herm (H g') z w
  subst : ∀ g, ∃ k, subst X (γ g) Q = .C k * Q ∧ χ (γ g).det * X.ι k = 1

variable {X H Q γ} [Nonempty J] (q : IsQuad X χ) (w : IsWeight γ X H Q χ)

include w in
theorem form_elim (a : (J → E) ⊕ Γ) : IsForm (sg X) (a.elim kr fun _ => ⊥) (a.elim (sqf (sg X)) H) := by
  cases a; exacts [isForm_squareForm _ _, w.form _]

theorem fair_range_elim_kr_four {I : Type} {v : I → (J → E) ⊕ Γ} (s : ∀ i ξ, v i = .inl ξ → ξ ∈ t) (u : IsTest (gen P t) U) :
    IsThetaAdmissible 1 (.range fun i => (v i).elim kr fun _ => ⊥) (four P U) :=
  fair_four_of_subset_insert_bot (u.mono Set.inter_subset_right) (fun y h => (u.3 h).1.2) <| Set.range_subset_iff.2 fun i => by
    cases e : v i; exacts [.inr ⟨_, s i _ e, rfl⟩, .inl rfl]

include q w

theorem isDist_eisensteinListCocycle {l} (s : ∀ ξ, .inl ξ ∈ (l : List ((J → E) ⊕ Γ)) → ξ ∈ t) : IsDist (gen X.conn t) (eisensteinListCocycle o X H Q l) := by
  unfold eisensteinListCocycle; split_ifs
  exacts [eis_dist q (fun _ => form_elim w _) (fun _ => fair_range_elim_kr_four fun i ξ e => s ξ (e ▸ List.getElem_mem _)) Q, .zero]

theorem coboundary_eisensteinListCocycle {l} (s : ∀ ξ, .inl ξ ∈ (l : List ((J → E) ⊕ Γ)) → ξ ∈ t) (u : IsTest (gen X.conn t) U) : cob (eisensteinListCocycle o X H Q · U) l = 0 := by
  obtain h | h := ne_or_eq l.length (n + 1)
  · exact Lin.cob_eq_zero fun _ _ _ => dif_neg (by omega)
  obtain ⟨v, rfl⟩ := exists_ofFn h
  simpa [cob_ofFn, -List.ofFn_succ, eisensteinListCocycle_ofFn, eis, theta, ← mul_div_assoc, ← Finset.sum_div, omega_ne_zero₃] using congrArg X.ι
    (ArtinSoluble.L.Op.gauss_cob q.rank (not_isReal_sg X) o.symm (fun i => form_elim w (v i)) (fair_range_elim_kr_four (fun i ξ e => s ξ (List.mem_ofFn.2 ⟨i, e⟩)) u) Q 1)

theorem eisensteinListCocycle_invariant (g l U) : eisensteinListCocycle o X H Q (List.map (Sum.map (· ᵥ* (γ g)⁻¹.val) (g * ·)) l) (act X.conn (γ g) '' U) = eisensteinListCocycle o X H Q l U := by
  obtain h | h := ne_or_eq l.length n
  · simp [eisensteinListCocycle, h]
  obtain ⟨v, rfl⟩ := exists_ofFn h
  obtain ⟨k, e, one⟩ := w.subst g
  have this (H U) : eis X H Q U = χ (γ g).det * eis X H (subst X (γ g) Q) U := by
    rw [e, eis, eis, theta_smul, _root_.map_mul, mul_div_assoc, ← mul_assoc, one, one_mul]
  rw [List.map_ofFn, eisensteinListCocycle_ofFn, eisensteinListCocycle_ofFn, this]
  refine (eis_act q _ (fun i z z' => ?_) Q U).symm
  rw [Function.comp_apply]
  cases v (o.symm i)
  · simp [herm_vecMul, -coe_units_inv]
  · exact w.herm ..

theorem moment_act_edge_invariant (hc : (lin J X.conn χ).IsCocycle n c) (u : IsTest (punct X.conn) U) (g t s) :
    moment₂ X Q (act X.conn (γ g) '' U) (edge c (List.map (· ᵥ* (γ g)⁻¹.val) t) γ (List.map (g * ·) s)) = moment₂ X Q U (edge c t γ s) := by
  obtain ⟨k, e, one⟩ := w.subst g
  have := integ_map (actHomeo X.conn (γ g)) _ (edge_dist γ hc _ _) (fun _ => (act_mem_punct _ _ _).2) u
    (continuous_poly X (subst X (γ g) Q)).continuousOn fun V v => edge_sym γ hc v g t s
  rw [show poly X (subst X (γ g) Q) ∘ actHomeo X.conn (γ g) = _ from funext (poly_subst q _ Q), e,
    show poly X (.C k * Q) = fun y => X.ι k * poly X Q y by ext; simp [poly], meas_mul, ← mul_assoc, one, one_mul] at this
  exact this.symm

theorem edge_theta (h : IsKatz X μ) (hc : (lin J X.conn χ).IsCocycle n c) {e : ℤ} (hm : IsPow X.conn μ fun U => e * cube o c U)
    (u : IsTest (punct X.conn) U) (inv : ∀ g, act X.conn (γ g) '' U = U) : ∃ b : List Γ → ℂ_[p], b [] = 0 ∧ (∀ g s, b (s.map (g * ·)) = b s) ∧
      ∀ v : Fin n → Γ, e * moment₂ X Q U (edge c [] γ (.ofFn v)) + (-1) ^ n * eis X (fun j => H (v (o.symm j))) Q U + cob b (.ofFn v) = 0 := by
  classical
  have card : Fintype.card J = n := by simpa using Fintype.card_congr o.symm
  have mem (t y) : y ∈ gen X.conn t ↔ y ∈ punct X.conn ∧ ((Lin.geom J X.conn χ).pos y).Over ⊥ t := by
    rw [gen, ← Lin.gen_eq X.conn χ]; simp [Lin.Pos.Over, Lin.Geom.gen]
  refine (join_exact (O := gen X.conn) (fun t => (isOpen_punct _).inter (Lin.gen_eq X.conn χ t ▸ Lin.Geom.isOpen_gen _ t)) (fun y => ?_)
    (fun s t le => Set.inter_subset_inter_right _ (general_anti le)) (fun g ξ => ξ ᵥ* (γ g)⁻¹.val) (fun g => actHomeo X.conn (γ g))
    (by ext; simp) (by simp) (fun _ _ => by ext; simp [-coe_units_inv]) (by simp [act_mul]) (fun g t y h => ⟨by simpa using h.1, ?_⟩)
    (fun t s U => e * moment₂ X Q U (edge c t γ s) + (-1) ^ n * if s = [] then 0 else eisensteinListCocycle o X H Q (t.map .inl ++ s.map .inr) U)
    (fun t s => ((meas_dist (integ _) _).const_mul _).add (.const_mul ?_ _)) (fun t U => ?_) (fun g t s U u => ?_) (fun t s U u => ?_)
    (u.mono fun y h => (mem _ _).2 ⟨h, ((Lin.geom J X.conn χ).punct y h).over⟩) inv).imp fun b h => ⟨h.1, h.2.1, fun v => ?_⟩
  · by_cases hy : y ∈ punct X.conn
    · simpa only [mem, hy, true_and] using Lin.Pos.exists_cone (bot_unique (((Lin.geom J X.conn χ).pos y).le ⊥))
        (((Lin.geom J X.conn χ).punct y hy).2.imp fun _ h => ⟨h, bot_le⟩)
    · exact ⟨⊤, inferInstance, fun t h => (hy h.1).elim⟩
  · rw [← Lin.gen_eq X.conn χ]
    exact (Lin.compat J X.conn χ).gen (γ g) (Lin.gen_eq X.conn χ t).superset ⟨y, h.2, rfl⟩
  · split_ifs; exacts [.zero, isDist_eisensteinListCocycle o q w (by simp)]
  · simp [show edge c t γ [] = 0 from funext fun _ => simplexCubeProduct_nil rfl]
  · rw [coe_actHomeo, moment_act_edge_invariant q w hc (test_punct u), ← eisensteinListCocycle_invariant o q w g _ U]
    simp only [List.map_eq_nil_iff, List.map_append, List.map_map, Function.comp_def, Sum.map_inl, Sum.map_inr]
  swap
  · simpa [eisensteinListCocycle_ofFn, card ▸ Fintype.card_ne_zero] using h.2.2 (.ofFn v)
  have e1 := moment_congr_of_isTest X Q u (m := cob (edge c · γ s) t + (-1 : ℤ) ^ t.length • cob (edge c t γ) s) (m' := lid c t γ s) fun V v => by
    simp only [Pi.add_apply, Pi.smul_apply, cob_apply, edge_cob γ hc v]
  have e2 := coboundary_eisensteinListCocycle o q w (l := t.map .inl ++ s.map .inr) (by simp) u
  rw [_root_.map_add, map_zsmul, map_cob, map_cob] at e1
  rw [cob_append, cob_map, cob_map, List.length_map] at e2
  simp only [zsmul_eq_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, cob_add, cob_mul] at e1 e2 ⊢
  obtain _ | ⟨g, _ | ⟨g', s⟩⟩ := s
  · rw [show lid c t γ [] = 0 from funext fun U => simplexCubeProduct_nil (congrFun hc.nil U)] at e1
    simp at e1; simp [e1]
  · have e3 : e * moment₂ X Q U (lid c t γ [g]) = (-1) ^ n * (-1) ^ t.length * eisensteinListCocycle o X H Q (t.map .inl) U := by
      obtain l | l := ne_or_eq t.length n
      · rw [show lid c t γ [g] = 0 from funext fun U => lid_length γ hc (by simp; omega)]; simp [eisensteinListCocycle, l]
      obtain ⟨ξ, rfl⟩ : ∃ ξ : Matrix J J E, t = .ofFn fun i => ξ (o i) := (exists_ofFn l).elim fun v e => ⟨v ∘ o.symm, by simpa using e⟩
      rw [← zsmul_eq_mul, ← map_zsmul, l, ← mul_pow, List.map_ofFn, eisensteinListCocycle_ofFn]
      refine ((moment_congr_of_isTest X Q u fun V v => ?_).trans (symbol_moment q h hm ξ (u.mono fun y h => general_anti
        (Set.range_subset_iff.2 fun j => List.mem_ofFn.2 ⟨o.symm j, by simp⟩) h.2) Q)).trans (by simp)
      rw [Pi.smul_apply, lid_one γ o hc ξ v]; simp [symbol, mul_left_comm]
    simp only [cob_cons, ArtinSoluble.Z.K.cob_nil, reduceCtorEq, ↓reduceIte, List.map_nil, List.append_nil] at e1 e2 ⊢
    linear_combination e * e1 + (-1) ^ n * e2 + e3
  · rw [moment_congr_of_isTest X Q u (m := lid c t γ _) (m' := 0) fun V v => ?_, _root_.map_zero] at e1
    · simp only [cob_cons, reduceCtorEq, ↓reduceIte] at e1 e2 ⊢
      linear_combination e * e1 + (-1) ^ n * e2
    by_cases z : ⨅ ξ ∈ t, Lin.kr ξ = ⊥
    · exact lid_length γ hc (by have := (Lin.geom J X.conn χ).rank t z; simp; omega)
    · exact lid_eq_zero_of_iInf_kr_ne_bot γ hc v z _

end ArtinAllFields.Kron.KroneckerKatzMeasure
