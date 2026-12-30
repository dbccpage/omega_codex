import Gln.GaussianModel.ArthurParameters.ChevalleyGroup.BigCell
import Mathlib.Algebra.Group.Pointwise.Set.ListOfFn
import Mathlib.RingTheory.Valuation.LocalSubring
import Mathlib.Topology.Algebra.Group.Matrix

set_option backward.isDefEq.respectTransparency false
attribute [-simp] zsmul_eq_mul nsmul_eq_mul
noncomputable section
namespace ArthurParameters.Chevalley
open Matrix Cartan
open scoped MatrixGroups
variable {ι n R S : Type} [Fintype ι] [DecidableEq ι] [Fintype n] [DecidableEq n] [CommRing R] [CommRing S] {C : Cartan ι} (G : Chevalley C n)
variable (α : C.Root)

theorem isUnipotent_iff {g} : G.IsUnipotent g ↔ g ∈ G.U R C.reg := by
  set M := AddSubsemigroup.closure (Set.range fun i => C.A i)
  have pos {μ} (h : μ ∈ M) : 0 < μ ⬝ᵥ C.reg :=
    AddSubsemigroup.closure_induction (p := fun μ _ => 0 < μ ⬝ᵥ C.reg) (by simp [C.A_reg_pos]) (by simp +contextual [add_pos]) h
  refine ⟨fun h => ⟨G.points_le_scheme h.1, fun a b => not_imp_comm.1 fun ne => pos (h.2 a b ne)⟩, fun h => ⟨G.U_le_points _ h, fun a b => ?_⟩⟩
  refine not_imp_comm.1 ((G.U_le _ (H := G.group (.only (· ∈ M) fun _ _ => add_mem)) (fun α (p : α.Pos) c => (G.x_mem_group α).2 (absurd ?_)) h).2 a b)
  obtain ⟨c, l, e⟩ := p.mem_cone
  lift c to ι → ℕ using l
  have : α.wt ∈ AddSubmonoid.closure (Set.range fun i => C.A i) := by
    rw [e, vecMul_eq_sum]
    exact sum_mem fun i _ => natCast_zsmul (C.A i) _ ▸ nsmul_mem (AddSubmonoid.subset_closure (by simp)) _
  exact (AddSubmonoid.closure_induction (motive := fun μ _ => μ = 0 ∨ μ ∈ M) (fun _ h => .inr (AddSubsemigroup.subset_closure h)) (.inl rfl)
    (by rintro _ _ - - (rfl | p) (rfl | q) <;> simp only [add_zero, zero_add, true_or, or_true, add_mem, *]) this).resolve_left α.wt_ne_zero

theorem continuous_sl [TopologicalSpace R] [IsTopologicalRing R] : Continuous (G.sl (R := R) α) := by
  refine Continuous.of_coeHom_comp (continuous_matrix fun a b => ?_)
  have (i j : Fin 2) : Continuous fun m : SL(2, R) => m i j := continuous_subtype_val.matrix_elem i j
  change Continuous fun m => (G.triple α).mat m a b
  simp only [Triple.mat, of_apply, mul_apply, exp_apply]
  split_ifs <;> fun_prop

theorem sl_mul_borel (i) (m : SL(2, R)) {b} (h : b ∈ G.P R C.reg) :
    ∃ b' ∈ G.P R C.reg, ∃ m', G.sl (C.simple i) m * b = b' * G.sl (C.simple i) m' := by
  obtain ⟨u, p, z, rfl⟩ := (G.mem_P _ C.isRegular_reg).1 h
  obtain ⟨c, rfl⟩ := G.exists_prod _ (C.nodup_roots _) (C.mem_roots _) p
  obtain ⟨d, q, k, e⟩ := G.prod_split (fun α => (C.mem_roots _ α).1) c i
  refine ⟨_, mul_mem (G.U_le _ (fun α p => G.x_mem_P α _ (le_of_lt (wall_pos.1 p).1)) (G.conj_mem_U _ (G.sl_mem_P _ _ (C.simple_wall i) (m * SL2.upper d)) k))
    (G.torus_mem_P _ z), SL2.twist (char (C.simple i).wt z)⁻¹ (m * SL2.upper d), ?_⟩
  rw [mul_assoc _ (G.torus z), ← sl_mul_torus, e]; simp [mul_assoc, sl_upper]

theorem iwasawa_of_rank_one (H : Subgroup (GL n R)) (h : ∀ i m, ∃ b ∈ G.P R C.reg, ∃ k ∈ H, G.sl (C.simple i) m = b * k) {g}
    (m : g ∈ G.points R) : ∃ u ∈ G.U R C.reg, ∃ z, ∃ k ∈ H, g = u * G.torus z * k := by
  have step (g : GL n R) (i m) : (∃ b ∈ G.P R C.reg, ∃ k ∈ H, g⁻¹ = b * k) → ∃ b ∈ G.P R C.reg, ∃ k ∈ H, (g * G.sl (C.simple i) m)⁻¹ = b * k := by
    intro ⟨b, p, k, q, e⟩
    obtain ⟨b', p', m', e'⟩ := G.sl_mul_borel i m⁻¹ p
    obtain ⟨b'', p'', k', q', e''⟩ := h i m'
    exact ⟨_, mul_mem p' p'', _, mul_mem q' q, by rw [_root_.mul_inv_rev, e, ← map_inv, ← mul_assoc, e', e'']; simp [mul_assoc]⟩
  obtain ⟨b, p, k, q, e⟩ := G.points_induction (P := fun g => ∃ b ∈ G.P R C.reg, ∃ k ∈ H, g⁻¹ = b * k) (inv_mem m)
    ⟨1, one_mem _, 1, one_mem _, by simp⟩ (fun g i _ => step g i _) fun g i => by rw [← sl_weyl]; exact step g i _
  obtain ⟨u, hu, z, rfl⟩ := (G.mem_P _ C.isRegular_reg).1 p
  exact ⟨u, hu, z, k, q, by rw [← e, inv_inv]⟩

section Valuation
variable (O : Type) {K : Type} [CommRing O] [IsDomain O] [Field K] [Algebra O K] [IsFractionRing O K] [ValuationRing O]

theorem iwasawa_valuation {g} (m : g ∈ G.points K) :
    ∃ u ∈ G.U K C.reg, ∃ z, ∃ k ∈ G.points O, g = u * G.torus z * GeneralLinearGroup.map (algebraMap O K) k := by
  suffices h : _ by simpa using G.iwasawa_of_rank_one ((G.points O).map (GeneralLinearGroup.map (algebraMap O K))) h m
  intro i m
  obtain ⟨k, e⟩ : ∃ k : SL(2, O), (m * k.map (algebraMap O K)) 1 0 = 0 := by
    by_cases c : m 1 0 = 0
    · exact ⟨1, by simpa⟩
    by_cases d : m 1 1 = 0
    · exact ⟨SL2.weyl, by rw [SL2.mul_apply]; simpa⟩
    obtain ⟨x, e⟩ | ⟨x, e⟩ := ValuationRing.isInteger_or_isInteger O (m 1 0 / m 1 1)
    · exact ⟨SL2.lower (-x), by rw [SL2.mul_apply]; simp [e]; field_simp; simp⟩
    · exact ⟨SL2.upper (-x) * SL2.weyl, by rw [SL2.mul_apply]; simp [e]; field_simp; simp⟩
  exact ⟨G.sl (C.simple i) (m * k.map (algebraMap O K)),
    G.sl_mem_group _ (by simp) (by simp) (absurd (C.A_reg_pos i).le) fun _ => e, _, ⟨_, G.sl_mem_points (C.simple i) k⁻¹, rfl⟩, by simp [map_sl]⟩

theorem mem_points_valuation {g} (m : GeneralLinearGroup.map (algebraMap O K) g ∈ G.points K) : g ∈ G.points O := by
  obtain ⟨u, p, z, k, q, e⟩ := G.iwasawa_valuation O m
  have := (G.mem_P_iff _).1 (mul_mem (G.U_le_P _ p) (G.torus_mem_P _ z))
  rw [← mul_inv_eq_of_eq_mul e, ← map_inv, ← map_mul] at this
  obtain ⟨u, p, z, e⟩ := (G.mem_P _ C.isRegular_reg).1 ((G.mem_P_iff _).2
    ⟨G.mem_scheme_of_map _ (IsFractionRing.injective O K) this.1, fun a b l => (IsFractionRing.to_map_eq_zero_iff (K := K)).1 (this.2 a b l)⟩)
  exact eq_mul_of_mul_inv_eq e ▸ mul_mem (mul_mem (G.U_le_points _ p) (G.torus_mem z)) q
end Valuation

theorem mem_points_of_minor {g} (m : g ∈ G.scheme R) (u : IsUnit (G.minor C.reg g.1)) : g ∈ G.points R := by
  obtain ⟨v, p, z, v', q, e⟩ := G.gauss C.isRegular_reg m u
  exact e ▸ mul_mem (mul_mem (G.U_le_points _ p) (G.torus_mem z)) (G.U_le_points _ q)

theorem exists_minor_field {K : Type} [Field K] {g} (m : g ∈ G.points K) : ∃ w, IsUnit (G.minor C.reg (G.lift w * g).1) := by
  obtain ⟨u, p, w, z, u', q, rfl⟩ := G.bruhat C.isRegular_reg C.isRegular_reg m
  have c := G.conj_lift_mem_U _ w⁻¹ p
  obtain ⟨v, p', y, v', q', e⟩ := G.gauss C.isRegular_reg c.1 (G.isUnit_minor_U _ c)
  obtain ⟨⟨z₁, e₁⟩, z₂, e₂⟩ := And.intro (G.lift_mul_lift (R := K) w w⁻¹) (G.lift_one (R := K))
  have t := G.torus_mem_P (R := K) C.reg
  use w⁻¹
  convert G.isUnit_minor_mul _ p' (mul_mem (mul_mem (mul_mem (t y) (G.U_le_P _ q')) (t (z₂ * z₁ * z))) (G.U_le_P _ q)) using 3
  rw [inv_mul_cancel] at e₁
  rw [map_mul, map_mul, ← e₂, ← e₁]; simp [← mul_assoc, ← e]

theorem span_minor {g} (m : g ∈ G.scheme R) : Ideal.span (Set.range fun w => G.minor C.reg (G.lift w * g).1) = ⊤ := by
  have nat {R S : Type} [CommRing R] [CommRing S] (f : R →+* S) (w g) :
      f (G.minor C.reg (G.lift w * g).1) = G.minor C.reg (G.lift w * GeneralLinearGroup.map f g).1 := by rw [map_minor, ← coe_map, map_mul, map_lift]
  have key (A : Type) [CommRing A] [IsDomain A] (X) (m : X ∈ G.scheme A) (ne : G.minor C.reg X.1 ≠ 0) (J : Ideal A) [J.IsPrime] :
      ∃ w, G.minor C.reg (G.lift w * X).1 ∉ J := by
    let B := Localization.AtPrime J
    obtain ⟨V, h, loc⟩ := IsLocalRing.exists_factor_valuationRing (algebraMap B (FractionRing B))
    set ψ : B →+* V := (algebraMap B (FractionRing B)).codRestrict V.toSubring h
    have : GeneralLinearGroup.map (ψ.comp (algebraMap A B)) X ∈ G.points V := G.mem_points_valuation V (K := FractionRing B) <|
      G.mem_points_of_minor (G.map_mem_scheme _ (G.map_mem_scheme _ m)) <| by
        simp only [coe_map, ← map_minor]
        exact ((map_ne_zero_iff _ (IsFractionRing.injective B _)).2 ((map_ne_zero_iff _ (FaithfulSMul.algebraMap_injective A B)).2 ne)).isUnit
    obtain ⟨w, u⟩ := G.exists_minor_field (G.map_mem_points (IsLocalRing.residue V) this)
    rw [← nat, ← nat] at u
    exact ⟨w, (IsLocalization.AtPrime.isUnit_to_map_iff B J _).1 (loc.1 _ (u.of_map _ _))⟩
  by_contra ne
  obtain ⟨J, _, le⟩ := Ideal.exists_le_maximal _ ne
  let π := Ideal.Quotient.mk G.ideal
  let X := GeneralLinearGroup.mk'' (π.mapMatrix (generic n)) (by rw [← RingHom.map_det, Ideal.Quotient.eq.2 G.det_mem_ideal]; simp)
  let φ := Ideal.Quotient.lift G.ideal (ev g.1) m
  have e : ev X.1 = π := MvPolynomial.ringHom_ext (by simp) fun p => ev_X _ p
  obtain ⟨w, no⟩ := key _ X (G.mem_scheme.2 fun P h => by rwa [e, Ideal.Quotient.eq_zero_iff_mem])
    (fun z => by simpa [map_minor] using Ideal.Quotient.eq_zero_iff_mem.1 ((G.map_minor _ π _).trans z) 1 (one_mem _)) (J.comap φ)
  exact no (le (Ideal.subset_span ⟨w, by rw [nat, show GeneralLinearGroup.map φ X = g from Units.ext (map_generic g.1)]⟩))

theorem exists_minor [IsLocalRing R] {g} (m : g ∈ G.scheme R) : ∃ w, IsUnit (G.minor C.reg (G.lift w * g).1) := by
  by_contra! no
  exact (IsLocalRing.maximalIdeal.isMaximal R).ne_top (top_le_iff.1 (G.span_minor m ▸ Ideal.span_le.2 (Set.range_subset_iff.2 no)))

theorem scheme_eq_points [IsLocalRing R] : G.scheme R = G.points R := G.points_le_scheme.antisymm' fun _ m =>
  have ⟨w, u⟩ := G.exists_minor m
  (mul_mem_cancel_left (G.lift_mem w)).1 (G.mem_points_of_minor (mul_mem (G.points_le_scheme (G.lift_mem w)) m) u)

open Pointwise in
theorem exists_covering_word : ∃ (d : ℕ) (α : Fin d → C.Root), ∀ (R : Type) [CommRing R] [IsLocalRing R], ∀ g ∈ G.scheme R,
    ∃ c : Fin d → R, (List.ofFn fun j => G.x (α j) (c j)).prod = g := by
  let W (R : Type) [CommRing R] (l : List C.Root) : Set (GL n R) := (l.map fun α => Set.range (G.x α)).prod
  have prod {R : Type} [CommRing R] (l c) : G.prod l c ∈ W R l := by
    induction l with
    | nil => rfl
    | cons α l ih => exact Set.mul_mem_mul ⟨_, rfl⟩ ih
  have one (R : Type) [CommRing R] (l) : 1 ∈ W R l := by simpa [Chevalley.prod] using prod (R := R) l 0
  have mul {R : Type} [CommRing R] {k l g h} (p : g ∈ W R k) (q : h ∈ W R l) : g * h ∈ W R (k ++ l) := by simpa [W] using Set.mul_mem_mul p q
  have flat {J R : Type} [CommRing R] (k : List J) (l : J → List C.Root) {j} (m : j ∈ k) : W R (l j) ⊆ W R (k.flatMap l) := fun g h => by
    obtain ⟨a, b, rfl⟩ := List.append_of_mem m
    simpa using mul (one R (a.flatMap l)) (mul h (one R (b.flatMap l)))
  have x {R : Type} [CommRing R] (α c) : G.x α c ∈ W R [α] := by simp [W]
  have sl {R : Type} [CommRing R] [IsLocalRing R] (α m) : G.sl α m ∈ W R [-α, α, -α, α] := by
    obtain ⟨a, b, c, d, rfl⟩ := SL2.exists_word m
    simp only [map_mul, sl_upper, sl_lower]
    exact mul (x _ _) (mul (mul (x _ _) (x _ _)) (x _ _))
  have word (k : List ι) : ∃ l, ∀ (R : Type) [CommRing R] [IsLocalRing R], (G.word k)⁻¹ ∈ W R l := by
    induction k with
    | nil => exact ⟨[], by simp [W]⟩
    | cons i k ih => obtain ⟨l, h⟩ := ih; exact ⟨_, fun R _ _ => by rw [word_cons, _root_.mul_inv_rev, ← sl_weyl, ← map_inv]; exact mul (h R) (sl (C.simple i) _)⟩
  have torus (s : Finset ι) : ∃ l, ∀ (R : Type) [CommRing R] [IsLocalRing R] (z : ι → Rˣ), G.torus (∏ i ∈ s, Pi.mulSingle i (z i)) ∈ W R l := by
    induction s using Finset.cons_induction with
    | empty => exact ⟨[], by simp [W]⟩
    | cons i s _ ih =>
      obtain ⟨l, h⟩ := ih
      refine ⟨[-C.simple i, C.simple i, -C.simple i, C.simple i] ++ l, fun R _ _ z => ?_⟩
      rw [Finset.prod_cons, map_mul]
      convert mul (sl (C.simple i) (SL2.diag (z i))) (h R z) using 2
      rw [sl_diag, cochar_eq]; congr 1; ext1 j; by_cases e : j = i <;> simp [e]
  choose L hL using word
  obtain ⟨T, hT⟩ := torus .univ
  have U {R : Type} [CommRing R] {ν u} (m : u ∈ G.U R ν) : u ∈ W R (C.roots ν) := by
    obtain ⟨c, rfl⟩ := G.exists_prod ν (C.nodup_roots ν) (C.mem_roots ν) m
    exact prod _ _
  let l := (Finset.univ.toList.flatMap fun w : C.Weyl => L w.exists_word.choose) ++ (C.roots (-C.reg) ++ T ++ C.roots C.reg)
  refine ⟨l.length, l.get, fun R _ _ g m => ?_⟩
  obtain ⟨w, u⟩ := G.exists_minor m
  obtain ⟨v, p, z, v', q, e⟩ := G.gauss C.isRegular_reg (mul_mem (G.points_le_scheme (G.lift_mem w)) m) u
  have : g ∈ W R (List.ofFn l.get) := by
    rw [List.ofFn_get, eq_inv_mul_of_mul_eq e]
    exact mul (flat _ _ (j := w) (by simp) (hL _ R)) (mul (mul (U p) (by simpa [Finset.univ_prod_mulSingle] using hT R z)) (U q))
  simp only [W, List.map_ofFn] at this
  obtain ⟨f, e⟩ := Set.mem_prod_list_ofFn.1 this
  choose c h using fun j => (f j).2
  exact ⟨c, by simp only [h, e]⟩

end ArthurParameters.Chevalley
