import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.OneFibre
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Control.InducedFibre
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Boundedness.Fibres
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Cx.OrdinaryControl
open Matrix Module Ch Lc Topology
variable {p n N : ℕ} [Fact p.Prime] {K R W : Type} [Field K] [NumberField K] [CommRing R] [AddCommGroup W] [Module R W] {X : Side p K}
  {S : Set (Pl K)}
  {G : Type} [Group G]
open Bd
attribute [local irreducible] lv nm

def leftRep (M : Submodule R (G → W)) (st : ∀ f ∈ M, ∀ g, (fun a => f (g * a)) ∈ M) : Representation R G M where
  toFun g := (LinearMap.funLeft R W (g⁻¹ * ·)).restrict fun f h => st f h g⁻¹
  map_one' := by ext; simp
  map_mul' _ _ := by ext f; exact congrArg f.1 (by simp [mul_assoc])

theorem leftRep_apply {M : Submodule R (G → W)} (st g f) : (leftRep M st g f).1 = fun a => f.1 (g⁻¹ * a) := rfl

theorem exists_evalGL_eq_rad_mul_levi (h : hb p n S) {v} (hv : v ∈ S) : ∃ w t, evG v h.1 = rad true w * levi (evG v (lv h).1, t) := by
  obtain ⟨w, e⟩ := exists_part_eq_rad_mul_levi_leviPart h
  replace e := congrArg (evG v) e
  rw [evalGL_part, if_pos hv, map_mul, evalGL_rad, evalGL_levi] at e
  exact ⟨_, _, e⟩

theorem last_row_eq_zero_of_mem_hb {g} (h : g ∈ hb p n S) (v) (hv : v ∈ S) : ∀ j : Fin n, (evG v g).val (.last n) j.castSucc = 0 :=
  let ⟨w, _, e⟩ := exists_evalGL_eq_rad_mul_levi ⟨g, h⟩ hv; (exists_rad_levi_iff true).1 ⟨w, _, e⟩

theorem reflection_of_leviPart_eq_one (lev : IsLev p S) {h : hb p n S} {a γ} (e : h.1 = a⁻¹ * X.emb γ * a) (one : ∀ v ∈ X.P, evG v (lv h).1 = 1) : Refl X a γ := fun v hv i j => by
  obtain ⟨w, t, E⟩ := exists_evalGL_eq_rad_mul_levi h⁻¹ (lev.wild (X.nonempty.2.1 hv))
  rw [map_inv lv, Prod.fst_inv, map_inv (evG v) (lv h).1, one v hv, inv_one, Subgroup.coe_inv, e,
    show (a⁻¹ * X.emb γ * a)⁻¹ = a⁻¹ * X.emb γ⁻¹ * a by simp [mul_assoc]] at E
  rw [E]
  cases i using Fin.lastCases <;> simp [mul_apply, Fin.sum_univ_castSucc, one_apply, (Fin.castSucc_ne_last j).symm]

variable [Algebra ℤ_[p] R] {π : Submodule R (GA K n → W)}

theorem eps_torsion (X : Side p K) (T) {x : (Af K)ˣ} {k} (h : x ^ p ^ k = 1) : eps p T R x = 1 :=
  Units.ext ((congrArg (algebraMap ℤ_[p] R) (padic_torsion X.odd (k := k) (x := (eps p T ℤ_[p] x).val)
    (by rw [← Units.val_pow_eq_pow_val, ← map_pow, h, map_one, Units.val_one]))).trans (map_one _))

theorem isSheaf_ind : IsSheaf (coef S (cong p K (n + 1)) (X.ind S π 1)) (hb p n S) := by
  have cpt (f) (hf : f ∈ coef S (cong p K (n + 1)) (X.ind S π 1)) : ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ b : hb p n S, a * b ∈ C := by
    obtain ⟨C, c, z⟩ := hf.2.2.2
    refine ⟨_, (isCompact_cong (p := 1)).mul c, fun a ne => ?_⟩
    obtain ⟨b, tri, m⟩ := BorelIwasawa.iwasawa a
    exact ⟨⟨_, part_mem_hb_of_mem_pb (mem_hyperplaneParabolic.2 fun j => tri (Fin.castSucc_lt_last j))⟩, _, part_mem_cong S m, _, not_not.1 (mt (z a) ne),
      ga_ext fun v => by by_cases h : v ∈ S <;> simp [h]⟩
  refine ⟨fun _ h => h.2.2.1, cpt, fun U o sat f hf => ?_⟩
  have E (a) {b} (m : b ∈ hb p n S) : U.indicator f (a * b) = if a ∈ U then f (a * b) else 0 := if_congr (sat a b m) rfl rfl
  refine ⟨End.ind_iff.2 fun a => ?_, fun u hu a => by rw [E a (part_compl_mem_hb_of_mem_cong hu), hf.2.1 u hu]; rfl, ?_,
    hf.2.2.2.imp fun C => And.imp_right fun z a h => by simp [z a h]⟩
  · simp only [E a (part_rad_mem_hb _), E a (part_levi_mem_hb _), Set.indicator_apply U f a]
    by_cases h : a ∈ U <;> simp only [h, if_true, if_false, smul_zero, implies_true, true_and]
    exacts [End.ind_iff.1 hf.1 a, π.zero_mem]
  obtain ⟨C, c, H⟩ := cpt f hf
  obtain ⟨V, hV, le⟩ := compact_open_separated_mul_left (c.inter_right o.1) o.2 Set.inter_subset_right
  obtain ⟨V', hV', le'⟩ := compact_open_separated_mul_left (c.inter_right o.compl.1) o.compl.2 Set.inter_subset_right
  filter_upwards [hf.2.2.1, hV, hV'] with x inv v v' a
  by_cases z : f a = 0
  · simp only [Set.indicator_apply, inv, z, ite_self]
  obtain ⟨b, m⟩ := H a z
  refine if_congr ?_ (inv a) rfl
  rw [← sat _ b b.2, ← sat a b b.2, mul_assoc]
  exact ⟨not_imp_not.1 fun h => le' (Set.mul_mem_mul v' ⟨m, h⟩), fun h => le (Set.mul_mem_mul v ⟨m, h⟩)⟩

variable (X S π) in
def fibre : Submodule R (hb p n S → W) := (coef S (cong p K (n + 1)) (X.ind S π 1)).map (LinearMap.funLeft R W Subtype.val)

theorem mem_fibre {x} : x ∈ fibre X S π ↔ ∃ f ∈ coef S (cong p K (n + 1)) (X.ind S π 1), (fun h : hb p n S => f h) = x := .rfl

variable (X S π) in
def fibreRep : Representation R (hb p n S) (fibre X S π) := leftRep _ (by rintro _ ⟨f, hf, rfl⟩ g; exact ⟨_, BorelIwasawa.coef_left hf g, rfl⟩)

theorem acyclic_fibre (lev : IsLev p S) (nil : IsNilpotent (p : R)) (pg : IsPGroup p G) (κ : G →* hb p n S)
    (ac : Acyclic ((leftRep (coef S (cong p K n) π) fun _ => BorelIwasawa.coef_left).comp ((MonoidHom.fst _ _).comp (lv.comp κ)))) :
    Acyclic ((fibreRep X S π).comp κ) := by
  have one (g) : nm R X (lv (κ g)) = 1 := (pg g).elim fun k e => map_eq_one_of_prime_pow_torsion (k := k) (by rw [← map_pow, ← map_pow, e, map_one, map_one])
  have ud (x : fibre X S π) : down R X x.1 ∈ coef S (cong p K n) π ∧ up R X (down R X x.1) = x.1 := by
    obtain ⟨f, hf, e⟩ := mem_fibre.1 x.2
    rw [← e]
    exact ⟨down_mem hf lev nil (eps_part lev), funext (up_down lev hf)⟩
  obtain ⟨i, hi⟩ : ∃ i : (hb p n S → W) →ₗ[R] GA K n → W, ∀ f, i f = down R X f :=
    ⟨⟨⟨down R X, fun _ _ => funext fun _ => by simp only [down, Pi.add_apply, smul_add, ite_add_zero]⟩,
      fun r _ => funext fun _ => by simp only [down, Pi.smul_apply, RingHom.id_apply, smul_ite_zero, smul_comm r]⟩, fun _ => rfl⟩
  obtain ⟨r, hr⟩ : ∃ r : (GA K n → W) →ₗ[R] hb p n S → W, ∀ f, r f = up R X f := ⟨.pi fun h => (nm R X (lv h) : R) • .proj (lv h).1, fun _ => rfl⟩
  refine acyclic_retract ac (i.restrict fun x h => (hi x).symm ▸ (ud ⟨x, h⟩).1)
    (r.restrict fun φ h => (hr φ).symm ▸ mem_fibre.2 ((exists_up lev nil h).imp fun _ => And.imp_right funext))
    (fun g x => Subtype.ext ?_) (fun g φ => Subtype.ext ?_) (fun x => Subtype.ext ?_) <;>
    simp only [LinearMap.restrict_apply, MonoidHom.comp_apply, MonoidHom.coe_fst, fibreRep, leftRep_apply, hi, hr]
  · obtain ⟨φ, e⟩ : ∃ φ, up R X φ = x.1 := ⟨_, (ud x).2⟩
    have d₁ := down_up (R := R) (X := X) lev φ 1
    simp only [one_mul] at d₁
    have : part Sᶜ (lv (κ g)).1 = 1 := by rw [← part_leviPart_fst, part_part]; simp
    funext a
    rw [← e, down_up lev, d₁]
    simp only [map_mul, map_inv, map_one, one, part_leviPart_fst, this, inv_one, one_mul, Prod.fst_inv, Prod.fst_one]
  · funext h
    simp only [up, map_mul, map_inv, one, inv_one, one_mul, Prod.fst_mul, Prod.fst_inv]
  · exact (ud x).2

end ArtinAllFields.Cx.OrdinaryControl
