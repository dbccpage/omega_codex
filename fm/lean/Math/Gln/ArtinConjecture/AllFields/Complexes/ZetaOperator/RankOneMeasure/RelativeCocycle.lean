import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.DistributionRelations
import Gln.ArtinConjecture.AllFields.Complexes.ZetaOperator.RankOneMeasure.Smoothing
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Basic.Action
noncomputable section
open scoped Classical Pointwise
namespace ArtinAllFields.Zeta.RankOneMeasure
open Matrix Ch ArtinAllFields.Cx Lc
open Kron (IsTest IsDist)
open ArtinSoluble.Z.K.Ad (ev_ext ev_idem)
open ArtinSoluble.Z.K (cob_map cob_congr cob_zero cob_sub cob_cob)
variable {K R : Type} [Field K] [NumberField K] [CommRing R] {P : Set (Pl K)} {U : Set (Af K)} {χ : Kˣ →* R} {n : ℕ}

@[ext] structure AffineLineMap (P : Set (Pl K)) where
  a : Kˣ
  t : K

@[simps] instance : Mul (AffineLineMap P) := ⟨fun g h => ⟨g.a * h.a, g.t + g.a * h.t⟩⟩
@[simps] instance : One (AffineLineMap P) := ⟨⟨1, 0⟩⟩
@[simps] instance : Inv (AffineLineMap P) := ⟨fun g => ⟨g.a⁻¹, -(g.a⁻¹.val * g.t)⟩⟩

instance : Group (AffineLineMap P) := .ofLeftAxioms (fun _ _ _ => by ext <;> simp <;> ring) (fun _ => by ext <;> simp) fun _ => by ext <;> simp

theorem ev_cl (v : Pl K) (x) : ev v (cl P x).val = if v ∈ P then ev v x.val else (ev v x.val)⁻¹ := by
  rw [← val_evalUnits, evU_cl]; split_ifs <;> simp [val_evalUnits]

theorem ev_princ (v : Pl K) (a : Kˣ) : ev v (princ a).val = algebraMap K _ a := rfl

instance : SMul (AffineLineMap P) (Af K) := ⟨fun g y => idem Pᶜ * algebraMap K _ g.t + (cl P (princ g.a⁻¹)).val * y⟩

theorem ax_smul (g : AffineLineMap P) (y : Af K) : g • y = idem Pᶜ * algebraMap K _ g.t + (cl P (princ g.a⁻¹)).val * y := rfl

instance : MulAction (AffineLineMap P) (Af K) where
  one_smul := by simp [ax_smul]
  mul_smul g h y := ev_ext fun v => by by_cases m : v ∈ P <;> simp [ax_smul, ev_cl, ev_idem, ev_princ, ev_alg, m] <;> ring

instance : ContinuousConstSMul (AffineLineMap P) (Af K) := ⟨fun g => by simp only [ax_smul]; fun_prop⟩

variable (P) in
abbrev transl : Subgroup (AffineLineMap P) := (MonoidHom.mk' AffineLineMap.a fun _ _ => rfl).ker

abbrev J1 : Type := Fin 1 × Fin 1

scoped instance : Unique J1 := ⟨⟨(0, 0)⟩, fun _ => Subsingleton.elim _ _⟩

def av (v : AffineLineMap P × Submodule K (J1 → K)) : Kron.Vx K J1 := ((GeneralLinearGroup.scalar _ v.1.a, v.2), (0, fun _ => v.1.t))

def Ok (s : List (AffineLineMap P × Submodule K (J1 → K))) : Prop := ∀ u ∈ s, ∀ v ∈ s, v.2 = ⊤ ∨ u.1.t = v.1.t

variable {s : List (AffineLineMap P × Submodule K (J1 → K))}

theorem Ok.allowed (o : Ok s) : (Kron.aff J1 P χ).allowed (s.map av) := by
  simp only [Kron.aff, List.forall_mem_map]
  intro u hu v hv
  obtain e | e := o u hu v hv <;> simp [av, Kron.along, e]

theorem test_vec (t : IsTest .univ U) : IsTest .univ {y : J1 → Af K | y (0, 0) ∈ U} :=
  ⟨(Homeomorph.funUnique J1 (Af K)).isCompact_preimage.2 t.compact, t.isOpen.preimage (Homeomorph.funUnique J1 (Af K)).continuous, Set.subset_univ _⟩

variable (c : List (Kron.Vx K J1) → Set (J1 → Af K) → R)

def ac (s : List (AffineLineMap P × Submodule K (J1 → K))) (U : Set (Af K)) : R := c (s.map av) {y | y (0, 0) ∈ U}

variable (P) in
def io : GeneralLinearOver K 1 →* (Af K)ˣ := (cl P).comp (princ.comp GeneralLinearGroup.det)

variable (P) in
def fx (v : FibreVertex₂ K 1) : AffineLineMap P × Submodule K (J1 → K) := (⟨v.g.det⁻¹, 0⟩, if (⊤, 0) ∈ v.fl then ⊥ else ⊤)

variable (P) in
def ek (t : List (FibreVertex₂ K 1)) : Set (Af K) → R := ac c (t.map (fx P))

theorem bot_or_top (F : CoordSubspace K 1) : F = ⊥ ∨ F = ⊤ := (is_simple_module_of_finrank_eq_one (K := K) (by simp)).eq_bot_or_eq_top F

@[simp] theorem smul_flag_eq₂ (γ : GeneralLinearOver K 1) (v : FibreVertex₂ K 1) : (γ • v).fl = v.fl := by
  refine (Set.image_congr fun F _ => ?_).trans (Set.image_id _)
  refine Prod.ext ?_ rfl
  obtain e | e := bot_or_top F.1
  · simp [e]
  · simpa [e, LinearMap.range_eq_top, Function.Surjective] using Kron.mulVec_surj γ

@[simp] theorem smul_g (γ : GeneralLinearOver K 1) (v : FibreVertex₂ K 1) : (γ • v).g = γ * v.g := rfl

theorem fib_rank_one_ok (s) : (fib K 1 1).ok s := fun _ _ _ => by omega

theorem of_bd {t} (h : (fib K 1 1).bd t) : (∀ v ∈ t, (⊤, 0) ∈ v.fl) ∨ ∀ v ∈ t, (⊤, 0) ∉ v.fl := by
  obtain ⟨F, ⟨a, b⟩ | ⟨a, b⟩⟩ := h
  · obtain rfl := (bot_or_top F).resolve_left a; exact .inl b
  · exact .inr fun v m k => by simpa [a] using v.chain.total k (b v m)

theorem affineLineVertex_smul (γ : GeneralLinearOver K 1) (v : FibreVertex₂ K 1) : fx P (γ • v) = (⟨γ.det⁻¹, 0⟩ * (fx P v).1, (fx P v).2) := by
  simp [fx, AffineLineMap.ext_iff, mul_comm]

theorem rankOneInclusion_smul (γ : GeneralLinearOver K 1) : io P γ • U = (⟨γ.det⁻¹, 0⟩ : AffineLineMap P) • U :=
  Set.image_congr fun y _ => by simp [ax_smul, io, Units.smul_def]

theorem ok_map_fx (t : List (FibreVertex₂ K 1)) : Ok (t.map (fx P)) := by simp only [Ok, List.forall_mem_map]; exact fun _ _ _ _ => .inr rfl

variable (P χ) in
structure IsRel (e : List (FibreVertex₂ K 1) → Set (Af K) → R) (U : Set (Af K)) : Prop where
  nil : e [] U = 0
  bd : ∀ t, (fib K 1 1).bd t → e t U = 0
  inv : ∀ (γ : GeneralLinearOver K 1) t, χ γ.det⁻¹ * e (List.map (γ • ·) t) (io P γ • U) = e t U
  closed : ∀ t, cob (e · U) t = 0

variable {c} (h : (Kron.aff J1 P χ).IsCocycle n c)
include h

theorem ac_dist (o : Ok s) : IsDist .univ (ac c s) := fun _ _ a b k => h.dist _ o.allowed _ _ (test_vec a) (test_vec b) (k.preimage _)

theorem ac_closed (o : Ok s) (t : IsTest .univ U) : cob (ac c · U) s = 0 :=
  (cob_map av (c · _) s).symm.trans (h.closed _ _ o.allowed (test_vec t))

theorem ac_inv (o : Ok s) (t : IsTest .univ U) (g : AffineLineMap P) : χ g.a * ac c (s.map fun v => (g * v.1, v.2)) (g • U) = ac c s U := by
  have key (g : AffineLineMap P) (k) (m : k ∈ (Kron.aff J1 P χ).sym) (h1 : ∀ v, k.1 (av v) = av (g * v.1, v.2)) (h2 : ∀ y, k.2.1 y (0, 0) = g • y (0, 0))
      {s U} (o : Ok s) (t : IsTest .univ U) : k.2.2 * ac c (s.map fun v => (g * v.1, v.2)) (g • U) = ac c s U := by
    refine Eq.trans (congrArg _ (congrArg₂ c (by simp only [List.map_map, Function.comp_def, h1]) ?_)) (h.sym k m _ _ o.allowed (test_vec t))
    refine Set.ext fun y => ⟨fun ⟨z, a, b⟩ => ⟨fun _ => z, a, funext fun i => ?_⟩, fun ⟨z, a, b⟩ => ⟨_, a, b ▸ (h2 z).symm⟩⟩
    rwa [Subsingleton.elim i (0, 0), h2]
  rw [← key ⟨g.a, 0⟩ _ (.inl ⟨GeneralLinearGroup.scalar _ g.a, rfl⟩) (fun v => ?_) (fun y => ?_) o t,
    ← key ⟨1, g.t⟩ _ (.inr ⟨(0, fun _ => g.t), rfl⟩) (fun v => ?_) (fun y => ?_) ?_ (test_smul t (⟨g.a, 0⟩ : AffineLineMap P))]
  · have : (⟨1, g.t⟩ * ⟨g.a, 0⟩ : AffineLineMap P) = g := by ext <;> simp
    simp only [List.map_map, Function.comp_def, smul_smul, ← mul_assoc, this]
    simp
  · simp only [Ok, List.forall_mem_map]
    exact fun u a v b => by simpa using o u a v b
  · simp [av, funext_iff]
  · simp [ax_smul, Kron.pt]
  · have : (GeneralLinearGroup.scalar J1 g.a).val.mulVecLin = g.a.val • .id := LinearMap.ext fun _ => by simp
    refine Prod.ext (Prod.ext (map_mul _ _ _).symm ?_) (by simp [av, Kron.actRat, funext_iff])
    exact (congrArg (Submodule.map · v.2) this).trans ((Submodule.map_smul _ _ _ g.a.ne_zero).trans v.2.map_id)
  · simp only [Kron.act, ← map_inv]
    exact ev_ext fun v => by by_cases m : v ∈ P <;> simp [-map_inv, Algebra.smul_def, ax_smul, ev_cl, ev_idem, ev_princ, ev_alg, m, mul_comm]

theorem ac_top (k : ∀ v ∈ s, v.2 = ⊤) (t : IsTest {y | idem P * y ≠ 0} U) : ac c s U = 0 := by
  by_cases ne : s = []
  · simp [ac, ne, h.nil]
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
  refine h.supp _ _ (Ok.allowed fun _ _ v m => .inl (k v m)) (test_vec t.univ) (Set.disjoint_left.2 fun y a b => t.sub a ?_)
  have := (b _ (List.mem_map_of_mem m)).1 (Pi.single (0, 0) 1) (by simp only [List.forall_mem_map]; exact fun v m => (k v m).ge trivial)
  simpa [mul_sub, Kron.pt_x, av] using this

theorem ek_eq_zero_of_isTest {s : List (FibreVertex₂ K 1)} (k : ∀ v ∈ s, (⊤, 0) ∈ v.fl) (t : IsTest {y | idem Pᶜ * y ≠ 0} U) : ek P c s U = 0 := by
  by_cases ne : s = []
  · simp [ek, ac, ne, h.nil]
  obtain ⟨v, m⟩ := List.exists_mem_of_ne_nil s ne
  refine h.supp _ _ (ok_map_fx s).allowed (test_vec t.univ) (Set.disjoint_left.2 fun y a b => t.sub a ?_)
  have := (b _ (List.mem_map_of_mem (List.mem_map_of_mem m))).2 (Pi.single (0, 0) 1)
    (by simp only [List.forall_mem_map]; exact fun v m => by simp [av, fx, k v m])
  simpa [mul_sub, Kron.pt_l, av, fx] using this

theorem isDist_univ_ek (s) : IsDist .univ (ek P c s) := ac_dist h (ok_map_fx s)

theorem cob_ek_eq_zero (t : IsTest .univ U) (s) : cob (ek P c · U) s = 0 := (cob_map (fx P) (ac c · U) s).symm.trans (ac_closed h (ok_map_fx s) t)

theorem ek_smul_invariant (t : IsTest .univ U) (γ : GeneralLinearOver K 1) (s) : χ γ.det⁻¹ * ek P c (List.map (γ • ·) s) (io P γ • U) = ek P c s U := by
  simpa only [ek, List.map_map, Function.comp_def, affineLineVertex_smul, rankOneInclusion_smul] using ac_inv h (ok_map_fx s) t ⟨γ.det⁻¹, 0⟩

theorem isRel_eisensteinKronecker (t : IsTest {y | idem P * y ≠ 0} U) (t' : IsTest {y | idem Pᶜ * y ≠ 0} U) : IsRel P χ (ek P c) U :=
  ⟨ek_eq_zero_of_isTest h (by simp) t', fun _ b => (of_bd b).elim (ek_eq_zero_of_isTest h · t') fun k => ac_top h (List.forall_mem_map.2 fun v m => if_neg (k v m)) t,
    ek_smul_invariant h t.univ, cob_ek_eq_zero h t.univ⟩

theorem exists_extension (k : Type) [Field k] [Module k R] (one : ∀ a, χ a = 1) (pos : n ≠ 0) :
    ∃ e : List (FibreVertex₂ K 1) → Set (Af K) → R, (∀ s, IsDist .univ (e s)) ∧ ∀ U, IsThin k (transl P) U → IsTest {y | idem Pᶜ * y ≠ 0} U →
      IsRel P χ e U ∧ (U ⊆ {y | idem P * y ≠ 0} → ∀ s, e s U = ek P c s U) := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero pos
  have ok (s : List (AffineLineMap P)) : Ok (s.map (·, ⊤)) := fun _ _ => List.forall_mem_map.2 fun _ _ => .inl rfl
  obtain ⟨b, b1, b2, b3⟩ := exists_primitive k (transl P)
    (fun ⟨a, (ha : a.a = 1)⟩ ⟨b, (hb : b.a = 1)⟩ => by ext <;> simp [ha, hb, add_comm]) {y : Af K | idem P * y ≠ 0}
    (fun g y m => by rw [Set.mem_setOf, ax_smul, mul_add, ← mul_assoc, Kron.idem_mul_compl, mul_left_comm]; simpa using m)
    (n := n) (fun s => ac c (s.map (·, ⊤))) (fun s => ac_dist h (ok s)) (fun s U l => congrFun (h.deg _ (by simpa using l)) _)
    (fun s U => ac_top h (List.forall_mem_map.2 fun _ _ => rfl))
    (fun g s U t => by simpa only [one, one_mul, List.map_map, Function.comp_def] using ac_inv h (ok s) t g)
    fun s U t => (cob_map _ (ac c · U) s).symm.trans (ac_closed h (ok s) t)
  let B (s : List (FibreVertex₂ K 1)) (U) : R := if ∀ v ∈ s, (⊤, 0) ∉ v.fl then b (s.map fun v => (fx P v).1) U else 0
  refine ⟨fun s U => ek P c s U - cob (B · U) s, fun s => (isDist_univ_ek h s).sub (.cob fun t _ => ?_), fun U th t => ?_⟩
  · simp only [B]; split_ifs; exacts [b1 _, .zero]
  specialize b3 U th
  refine ⟨⟨by simp [ek_eq_zero_of_isTest h (s := []) (by simp) t], fun s bd => ?_, fun γ s => ?_, fun s => ?_⟩, fun o s => by simp [B, (b3 _).1 o]⟩
  · obtain k | k := of_bd bd
    · rw [ek_eq_zero_of_isTest h k t, cob_congr (c' := fun _ => 0), cob_zero, sub_zero]
      rintro (_ | ⟨v, r⟩) le -
      · simp [B, b2]
      · simp [B, k v (le (by simp))]
    · rw [sub_eq_zero, cob_congr (c := (B · U)) fun r le _ => if_pos fun v m => k v (le m), ← cob_map _ (b · U), ← (b3 _).2.2, List.map_map]
      exact congrArg (ac c · U) (List.map_congr_left fun v m => Prod.ext rfl (if_neg (k v m)))
  · rw [mul_sub, ek_smul_invariant h t.univ, one, one_mul, cob_map]
    refine congrArg _ (cob_congr fun r _ _ => if_congr (by simp) ?_ rfl)
    simpa only [List.map_map, Function.comp_def, affineLineVertex_smul, rankOneInclusion_smul] using (b3 (r.map fun v => (fx P v).1)).2.1 ⟨γ.det⁻¹, 0⟩
  · rw [cob_sub, cob_ek_eq_zero h t.univ, cob_cob, sub_zero]

end ArtinAllFields.Zeta.RankOneMeasure
