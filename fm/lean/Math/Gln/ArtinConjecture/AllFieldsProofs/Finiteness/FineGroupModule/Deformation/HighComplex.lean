import Gln.ArtinConjecture.AllFieldsProofs.Finiteness.FineGroupModule.Deformation.Coefficients
import Gln.ArtinConjecture.AllFields.Complexes.OrdinaryChains.Local.Blocks
set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
open scoped Classical Pointwise Topology
namespace ArtinAllFieldsProofs.FineGroupModule
open ArtinAllFields.Cx ArtinAllFields.Cx.Ind ArtinAllFields.Cx.Lc

variable {p n : ℕ} {K : Type} [Field K] [NumberField K] {T : Set (Pl K)}

theorem val_rad_levi_cc (w : Fin n → Af K) (m : GA K n × GA K 1) (i j : Fin n) :
    (rad true w * levi m).val i.castSucc j.castSucc = m.1.val i j := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

variable (n T) in
def parabolicAtPlaces : Subgroup (GA K (n + 1)) where
  carrier := {x | ∃ w m, part T x = rad true w * levi m}
  one_mem' := ⟨0, 1, by simp⟩
  mul_mem' := by
    rintro x y ⟨w, m, hx⟩ ⟨w', m', hy⟩
    exact ⟨_, _, by rw [map_mul, hx, hy, rad_levi_mul]⟩
  inv_mem' := by
    rintro x ⟨w, m, hx⟩
    exact ⟨Matrix.mulVec (radAct true m⁻¹) (-w), m⁻¹, by rw [map_inv, hx, mul_inv_rev, ← rad_neg, ← map_inv, levi_mul_rad]⟩

variable (n T) in
def leviProjectionAtPlaces : parabolicAtPlaces n T →* GA K n × GA K 1 where
  toFun x := (split true (part T (x : GA K (n + 1)))).2
  map_one' := by
    show (split true (part T (1 : GA K (n + 1)))).2 = 1
    rw [map_one, show (1 : GA K (n + 1)) = rad true 0 * levi 1 by simp, split_eq]
  map_mul' x y := by
    obtain ⟨w, m, hx⟩ := x.2
    obtain ⟨w', m', hy⟩ := y.2
    show (split true (part T ((x : GA K (n + 1)) * (y : GA K (n + 1))))).2 = (split true (part T (x : GA K (n + 1)))).2 * (split true (part T (y : GA K (n + 1)))).2
    rw [map_mul, hx, hy, rad_levi_mul, split_eq, split_eq, split_eq]

theorem exists_part_eq_radical_mul_leviProjectionAtPlaces (x : parabolicAtPlaces n T) : ∃ w, part T (x : GA K (n + 1)) = rad true w * levi (leviProjectionAtPlaces n T x) := by
  obtain ⟨w, m, hx⟩ := x.2
  refine ⟨w, ?_⟩
  rw [hx]
  show _ = rad true w * levi (split true (part T (x : GA K (n + 1)))).2
  rw [hx, split_eq]


theorem val_radical_mul_levi_last_last (w : Fin n → Af K) (m : GA K n × GA K 1) :
    (rad true w * levi m).val (Fin.last n) (Fin.last n) = m.2.val 0 0 := by
  simp [Matrix.mul_apply, Fin.sum_univ_castSucc]

theorem leviProjectionAtPlaces_fst_val (x : parabolicAtPlaces n T) (i j : Fin n) : (leviProjectionAtPlaces n T x).1.val i j = (part T (x : GA K (n + 1))).val i.castSucc j.castSucc := by
  obtain ⟨w, hw⟩ := exists_part_eq_radical_mul_leviProjectionAtPlaces x
  rw [hw, val_rad_levi_cc]

theorem leviProjectionAtPlaces_snd_val (x : parabolicAtPlaces n T) (i j : Fin 1) : (leviProjectionAtPlaces n T x).2.val i j = (part T (x : GA K (n + 1))).val (Fin.last n) (Fin.last n) := by
  obtain ⟨w, hw⟩ := exists_part_eq_radical_mul_leviProjectionAtPlaces x
  rw [hw, val_radical_mul_levi_last_last, Subsingleton.elim i 0, Subsingleton.elim j 0]

variable (p T) in
def highGrp (Hs : Subgroup (GA K n)) : Subgroup (GA K (n + 1)) :=
  (Hs.comap ((MonoidHom.fst _ _).comp (leviProjectionAtPlaces n T))).map (parabolicAtPlaces n T).subtype ⊓ (cong p K (n + 1)).comap (part Tᶜ)

theorem highGrp_le (Hs : Subgroup (GA K n)) : highGrp p T Hs ≤ parabolicAtPlaces n T := fun _ h => by
  obtain ⟨⟨y, hy⟩, -, rfl⟩ := (Subgroup.mem_inf.1 h).1
  exact hy

variable (p T) in
def highL (Hs : Subgroup (GA K n)) : highGrp p T Hs →* Hs :=
  ((MonoidHom.fst _ _).comp ((leviProjectionAtPlaces n T).comp (Subgroup.inclusion (highGrp_le Hs)))).codRestrict Hs fun x => by
    obtain ⟨y, hy, e⟩ := (Subgroup.mem_inf.1 x.2).1
    have : Subgroup.inclusion (highGrp_le Hs) x = y := Subtype.ext e.symm
    simp only [MonoidHom.comp_apply, this]
    exact hy

variable (p T) in
def highLeviSnd (Hs : Subgroup (GA K n)) : highGrp p T Hs →* GA K 1 :=
  (MonoidHom.snd _ _).comp ((leviProjectionAtPlaces n T).comp (Subgroup.inclusion (highGrp_le Hs)))

theorem continuous_highLeviFst (Hs : Subgroup (GA K n)) : Continuous fun x : highGrp p T Hs => ((highL p T Hs x : Hs) : GA K n) := by
  have : Continuous (Hs.subtype.comp (highL p T Hs)) := continuous_of_val (by
    refine continuous_matrix fun i j => ?_
    show Continuous fun x : highGrp p T Hs => (leviProjectionAtPlaces n T (Subgroup.inclusion (highGrp_le Hs) x)).1.val i j
    simp only [leviProjectionAtPlaces_fst_val, Subgroup.coe_inclusion]
    exact (Units.continuous_val.comp ((continuous_part (B := Matrix (Fin (n + 1)) (Fin (n + 1)) (Af K)) T).comp
      continuous_subtype_val)).matrix_elem _ _)
  exact this

theorem continuous_highLeviSnd (Hs : Subgroup (GA K n)) : Continuous (highLeviSnd p T Hs) := continuous_of_val (by
  refine continuous_matrix fun i j => ?_
  show Continuous fun x : highGrp p T Hs => (leviProjectionAtPlaces n T (Subgroup.inclusion (highGrp_le Hs) x)).2.val i j
  simp only [leviProjectionAtPlaces_snd_val, Subgroup.coe_inclusion]
  exact (Units.continuous_val.comp ((continuous_part (B := Matrix (Fin (n + 1)) (Fin (n + 1)) (Af K)) T).comp
    continuous_subtype_val)).matrix_elem _ _)


section imp
variable [Fact p.Prime] {B W : Type} [CommRing B] [Algebra ℤ_[p] B] [AddCommGroup W] [Module B W]

theorem part_rad_levi {w : Fin n → Af K} {m : GA K n × GA K 1} {y : GA K (n + 1)} (hy : part T y = y) (e : y = rad true w * levi m) :
    part T m.1 = m.1 ∧ part T m.2 = m.2 := by
  have := congrArg (split true) (e.symm.trans ((hy.symm.trans (congrArg (part T) e)).trans (by rw [map_mul, part_rad, part_levi])))
  rw [split_eq, split_eq] at this
  have h2 := (Prod.ext_iff.1 this).2
  exact ⟨(congrArg Prod.fst h2).symm, (congrArg Prod.snd h2).symm⟩

theorem high_eqv (X : Side p K) {Hs : Subgroup (GA K n)} (π : Submodule B (GA K n → W)) (ψ : Hs →* Bˣ) (χ : (Af K)ˣ →* Bˣ)
    (hi : IsIndAt T π Hs ψ) {f : GA K (n + 1) → W} (hf : f ∈ coef T (cong p K (n + 1)) (X.ind T π χ)) (a : GA K (n + 1))
    (x : highGrp p T Hs) :
    f (a * x) = (ψ (highL p T Hs x) * eps p X.P B (X.cls ((highL p T Hs x : Hs) : GA K n)) *
      (χ * eps p X.P B ^ n)⁻¹ (part T (X.cls (highLeviSnd p T Hs x)))) • f a := by
  obtain ⟨h1, h2, -, -⟩ := hf
  set F := fun b => f (a * part T b) with hF
  have Fp (b : GA K (n + 1)) : F (part T b) = F b := by simp only [hF, part_part, Set.inter_self]
  have ind := h1 a
  set z := Subgroup.inclusion (highGrp_le Hs) x with hz
  obtain ⟨w, hw⟩ := exists_part_eq_radical_mul_leviProjectionAtPlaces z
  set m := leviProjectionAtPlaces n T z with hm
  have hzx : (z : GA K (n + 1)) = x := rfl
  have hL : ((highL p T Hs x : Hs) : GA K n) = m.1 := rfl
  have hD : highLeviSnd p T Hs x = m.2 := rfl
  have xc : part Tᶜ (x : GA K (n + 1)) ∈ cong p K (n + 1) := (Subgroup.mem_inf.1 x.2).2
  have e0 : f (a * x) = F (rad true w * levi m) := by
    have : f (a * part T (x : GA K (n + 1)) * part Tᶜ (part Tᶜ (x : GA K (n + 1)))) = f (a * part T (x : GA K (n + 1))) := h2 _ xc _
    rw [part_part, Set.inter_self, mul_assoc, part_mul_compl] at this
    rw [this, ← hw, ← hzx]
    simp only [hF, part_part, Set.inter_self]
  have hc : levi m⁻¹ * rad true w * levi m = rad true (Matrix.mulVec (radAct true m⁻¹) w) := by
    rw [levi_mul_rad, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  have e1 : F (rad true w * levi m) = F (levi m) := by
    have : rad true w * levi m = levi m * rad true (Matrix.mulVec (radAct true m⁻¹) w) := by
      rw [← hc, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
    rw [this]
    have k : F (levi m * rad true (Matrix.mulVec (radAct true m⁻¹) w)) =
        F (levi m * part T (rad true (Matrix.mulVec (radAct true m⁻¹) w))) := by
      simp only [hF, map_mul, part_part, Set.inter_self]
    rw [k]; exact (ind (levi m)).1 _
  have e2 : F (levi m) = ((χ * eps p X.P B ^ n)⁻¹ (part T (X.cls m.2)) : B) • F (levi (m.1, 1)) := by
    have hm' : levi m = levi (m.1, 1) * levi (1, m.2) := by rw [← map_mul]; simp
    rw [hm']
    have k : F (levi (m.1, 1) * levi (1, m.2)) = F (levi (m.1, 1) * part T (levi (1, m.2))) := by
      simp only [hF, map_mul, part_part, Set.inter_self]
    rw [k]; exact (ind (levi (m.1, 1))).2.1 m.2
  have hg : m.1 ∈ Hs := by simpa [hL] using (highL p T Hs x).2
  have e3 : F (levi (m.1, 1)) = ((eps p X.P B (X.cls m.1) : B) * (ψ ⟨m.1, hg⟩ : B)) • f a := by
    have φm := (hi.mem _).1 (ind 1).2.2
    have := φm.eqv 1 ⟨m.1, hg⟩
    simp only [one_mul, map_one, inv_one, Units.val_one, one_smul, mul_one] at this
    simp only [part_part, Set.inter_self, Prod.mk_one_one, map_one, mul_one, map_inv] at this
    show f (a * part T (levi (m.1, 1))) = _
    calc f (a * part T (levi (m.1, 1))) = (eps p X.P B (X.cls m.1) : B) • (((eps p X.P B (X.cls m.1))⁻¹ : Bˣ) : B) •
          f (a * part T (levi (m.1, 1))) := by rw [smul_smul, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_smul]
      _ = (eps p X.P B (X.cls m.1) : B) • (ψ ⟨m.1, hg⟩ : B) • f a := by rw [this]; rfl
      _ = _ := by rw [mul_smul]
  rw [e0, e1, e2, e3, smul_smul, Units.smul_def, Units.val_mul, Units.val_mul, hD, hL]
  congr 1
  have hψ : ψ (highL p T Hs x) = ψ ⟨m.1, hg⟩ := rfl
  rw [hψ]; ring
end imp


section cptSec
variable [Fact p.Prime] {B W : Type} [CommRing B] [Algebra ℤ_[p] B] [AddCommGroup W] [Module B W]

theorem ind_split (X : Side p K) {π : Submodule B (GA K n → W)} {χ : (Af K)ˣ →* Bˣ} {F : GA K (n + 1) → W} (hF : F ∈ X.ind T π χ)
    (k : GA K (n + 1)) (w : Fin n → Af K) (m : GA K n × GA K 1) :
    F (k * part T (rad true w * levi m)) = ((χ * eps p X.P B ^ n)⁻¹ (part T (X.cls m.2)) : B) • F (k * part T (levi (m.1, 1))) := by
  have hc : rad true w * levi m = levi m * rad true (Matrix.mulVec (radAct true m⁻¹) w) := by
    have : levi m⁻¹ * rad true w * levi m = rad true (Matrix.mulVec (radAct true m⁻¹) w) := by
      rw [levi_mul_rad, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
    rw [← this, ← mul_assoc, ← mul_assoc, ← map_mul, mul_inv_cancel, map_one, one_mul]
  have hm' : levi m = levi (m.1, 1) * levi (1, m.2) := by rw [← map_mul]; simp
  rw [hc, map_mul, ← mul_assoc, (hF _).1, hm', map_mul, ← mul_assoc, (hF _).2.1]

set_option maxHeartbeats 1000000 in
theorem high_cpt (X : Side p K) {Hs : Subgroup (GA K n)} (π : Submodule B (GA K n → W)) (ψ : Hs →* Bˣ) (χ : (Af K)ˣ →* Bˣ)
    (hi : IsIndAt T π Hs ψ) {f : GA K (n + 1) → W} (hf : f ∈ coef T (cong p K (n + 1)) (X.ind T π χ)) :
    ∃ C, IsCompact C ∧ ∀ a, f a ≠ 0 → ∃ h : highGrp p T Hs, a * h ∈ C := by
  have np : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
  obtain ⟨h1, h2, h3, C₁, hC₁, h4⟩ := hf
  obtain ⟨t₁, ht₁⟩ := hC₁.elim_finite_subcover (fun c : C₁ => (c : GA K (n + 1)) • (cong p K (n + 1) : Set (GA K (n + 1))))
    (fun c => isOpen_cong.smul _) fun c hc => Set.mem_iUnion.2 ⟨⟨c, hc⟩, Set.mem_smul_set.2 ⟨1, one_mem _, mul_one c⟩⟩
  let KT : Set (GA K (n + 1)) := part T '' (cong 1 K (n + 1) : Set (GA K (n + 1)))
  have cKT : IsCompact KT := isCompact_cong.image (continuous_part T)
  obtain ⟨O, hO, oO, mO⟩ := mem_nhds_iff.1 h3
  obtain ⟨t₂, ht₂⟩ := cKT.elim_finite_subcover (fun x : KT => {z | z * (x : GA K (n + 1))⁻¹ ∈ O})
    (fun x => oO.preimage (continuous_mul_const _)) (fun z hz => Set.mem_iUnion.2 ⟨⟨z, hz⟩, by simpa using mO⟩)
  have φm (y k : GA K (n + 1)) : IsInd ψ (fun g : GA K n => ((eps p X.P B (X.cls g)⁻¹ : Bˣ) : B) •
      (fun b => f (y * part T b)) (k * part T (levi (g, 1)))) := (hi.mem _).1 ((h1 y) k).2.2
  choose D cD hD using fun (y k : GA K (n + 1)) => (φm y k).cpt
  have cl : Continuous (fun c : GA K n => levi (part (B := Matrix (Fin n) (Fin n) (Af K)) T c, (1 : GA K 1))) :=
    (continuous_levi (n := n) (A := Af K)).comp ((continuous_part (B := Matrix (Fin n) (Fin n) (Af K)) T).prodMk continuous_const)
  have cC (y k : GA K (n + 1)) : IsCompact (KT * ((fun c : GA K n => levi (part (B := Matrix (Fin n) (Fin n) (Af K)) T c,
      (1 : GA K 1))) '' D y k) * {y}) := (cKT.mul ((cD y k).image cl)).mul isCompact_singleton
  refine ⟨⋃ i ∈ t₁, ⋃ j ∈ t₂, KT * ((fun c : GA K n => levi (part (B := Matrix (Fin n) (Fin n) (Af K)) T c, (1 : GA K 1))) '' D (part Tᶜ (i : GA K (n + 1))) (j : GA K (n + 1))) *
      {part Tᶜ (i : GA K (n + 1))},
    t₁.isCompact_biUnion fun i _ => t₂.isCompact_biUnion fun j _ => cC _ _,
    fun a ha => ?_⟩
  have hTa : part Tᶜ a ∈ C₁ := by_contra fun hm => ha (h4 a hm)
  obtain ⟨i, hi1, hm⟩ := Set.mem_iUnion₂.1 (ht₁ hTa)
  obtain ⟨u, hu, hiu⟩ := Set.mem_smul_set.1 hm
  set y := part Tᶜ (i : GA K (n + 1)) with hy
  have ey : part Tᶜ a = y * part Tᶜ u := by rw [← map_mul, ← smul_eq_mul, hiu, part_part, Set.inter_self]
  obtain ⟨b, hb, hab⟩ := BorelIwasawa.iwasawa (part T a)
  set b' := part T b with hb'def
  have hb' : b' ∈ BorelIwasawa.borel₂ (n + 1) K := BorelIwasawa.part_mem_borel hb T
  set k := part T a * b' with hkdef
  have Tk : part T k = k := by simp only [hkdef, hb'def, map_mul, part_part, Set.inter_self]
  have hk : k ∈ KT := ⟨part T a * b, hab, by simp only [hkdef, hb'def, map_mul, part_part, Set.inter_self]⟩
  obtain ⟨j, hj2, hkj⟩ := Set.mem_iUnion₂.1 (ht₂ hk)
  have Tj : part T (j : GA K (n + 1)) = j := by
    obtain ⟨c, -, hc⟩ := j.2
    rw [← hc, part_part, Set.inter_self]
  set β := b'⁻¹ with hβdef
  have Tβ : part T β = β := by simp only [hβdef, hb'def, map_inv, part_part, Set.inter_self]
  obtain ⟨w, m, hwm⟩ : ∃ w m, β = rad true w * levi m := (exists_rad_levi_iff true).2 fun l => by
    exact (inv_mem hb' : β ∈ BorelIwasawa.borel₂ (n + 1) K) (Fin.castSucc_lt_last l)
  have Tm := part_rad_levi Tβ hwm
  have hkβ : part T (k * β) = k * β := by rw [map_mul, Tk, Tβ]
  have a_eq : a = k * β * (y * part Tᶜ u) := by
    calc a = part T a * part Tᶜ a := (part_mul_compl T a).symm
      _ = k * β * (y * part Tᶜ u) := by rw [ey, hkdef, hβdef, mul_inv_cancel_right]
  have fa : f a = f (y * part T (k * part T (rad true w * levi m))) := by
    have c1 : k * β * y = y * (k * β) := by
      rw [← hkβ, hy]; exact (part_commute T Tᶜ disjoint_compl_right (k * β) i).eq
    calc f a = f (k * β * y * part Tᶜ u) := by rw [a_eq, mul_assoc (k * β)]
      _ = f (k * β * y) := h2 u hu _
      _ = f (y * part T (k * part T (rad true w * levi m))) := by rw [c1, ← hwm, Tβ, hkβ]
  have sp := ind_split X (F := fun x => f (y * part T x)) (h1 y) k w m
  rw [← fa] at sp
  have nz : f (y * part T (k * part T (levi (m.1, 1)))) ≠ 0 := fun e => ha (by rw [sp, e, smul_zero])
  have sm' : f (y * part T (k * part T (levi (m.1, 1)))) = f (y * part T ((j : GA K (n + 1)) * part T (levi (m.1, 1)))) := by
    have e1 : y * part T (k * part T (levi (m.1, 1))) = (k * (j : GA K (n + 1))⁻¹) * (y * part T ((j : GA K (n + 1)) * part T (levi (m.1, 1)))) := by
      have cyk : k * y = y * k := by rw [← Tk, hy]; exact (part_commute T Tᶜ disjoint_compl_right k i).eq
      have cyj : (j : GA K (n + 1)) * y = y * j := by rw [← Tj, hy]; exact (part_commute T Tᶜ disjoint_compl_right (j : GA K (n + 1)) i).eq
      set L := part T (part T (levi (m.1, (1 : GA K 1))))
      rw [map_mul (part T) k, Tk, map_mul (part T) (j : GA K (n + 1)), Tj]
      rw [← mul_assoc y (j : GA K (n + 1)), ← cyj, mul_assoc (j : GA K (n + 1)), mul_assoc k, inv_mul_cancel_left, ← mul_assoc, ← cyk,
        mul_assoc]
    rw [e1]
    exact hO hkj _
  have nzφ : (fun g : GA K n => ((eps p X.P B (X.cls g)⁻¹ : Bˣ) : B) •
      (fun b => f (y * part T b)) ((j : GA K (n + 1)) * part T (levi (g, 1)))) m.1 ≠ 0 := by
    simp only
    rw [← sm']
    exact fun e => nz ((Units.isUnit _).smul_eq_zero.1 e)
  obtain ⟨s, hs⟩ := hD y j m.1 nzφ
  set u' := part Tᶜ u with hu'
  set e := levi (part T ((m.1 : GA K n) * (s : GA K n)), (1 : GA K 1)) with he
  have Te : part T e = e := by rw [he, part_levi, part_part, Set.inter_self, map_one]
  have Tce : part Tᶜ e = 1 := by rw [he, part_levi, part_part, Set.compl_inter_self, part_empty, map_one, Prod.mk_one_one, map_one]
  have Tcβ : part Tᶜ β = 1 := by rw [← Tβ, part_part, Set.compl_inter_self, part_empty]
  have Tu' : part T u' = 1 := by rw [hu', part_part, Set.inter_compl_self, part_empty]
  have Tcu' : part Tᶜ u' = u' := by rw [hu', part_part, Set.inter_self]
  have comm (z c : GA K (n + 1)) (hz : part T z = z) (hc : part Tᶜ c = c) : z * c = c * z := by
    rw [← hz, ← hc]; exact (part_commute T Tᶜ disjoint_compl_right z c).eq
  have Tcy : part Tᶜ y = y := by rw [hy, part_part, Set.inter_self]
  have Tcc : part Tᶜ (y * u') = y * u' := by rw [map_mul, Tcy, Tcu']
  set w₃ := Matrix.mulVec (radAct true m⁻¹) (-w)
  have iβ : β⁻¹ = rad true w₃ * levi m⁻¹ := by rw [hwm, mul_inv_rev, ← rad_neg, ← map_inv, levi_mul_rad]
  set hh := β⁻¹ * e * u'⁻¹ with hhdef
  have Thh : part T hh = rad true w₃ * levi (m⁻¹ * ((part T ((m.1 : GA K n) * (s : GA K n))), (1 : GA K 1))) := by
    rw [hhdef, map_mul (part T) (β⁻¹ * e) u'⁻¹, map_mul (part T) β⁻¹ e, map_inv (part T) u', map_inv (part T) β, Tu', inv_one, mul_one, Te,
      Tβ, iβ, mul_assoc, he, ← map_mul]
  have hpar : hh ∈ parabolicAtPlaces n T := ⟨_, _, Thh⟩
  have hlev : (leviProjectionAtPlaces n T ⟨hh, hpar⟩).1 ∈ Hs := by
    have : leviProjectionAtPlaces n T ⟨hh, hpar⟩ = m⁻¹ * ((part T ((m.1 : GA K n) * (s : GA K n))), (1 : GA K 1)) := by
      show (split true (part T hh)).2 = _
      rw [Thh, split_eq]
    rw [this, Prod.fst_mul, Prod.fst_inv, map_mul, Tm.1, inv_mul_cancel_left]
    exact hi.part_mem s.2
  have hcong : part Tᶜ hh ∈ cong p K (n + 1) := by
    rw [hhdef, map_mul (part Tᶜ) (β⁻¹ * e) u'⁻¹, map_mul (part Tᶜ) β⁻¹ e, map_inv (part Tᶜ) u', map_inv (part Tᶜ) β, Tcβ, Tce, inv_one,
      one_mul, one_mul, Tcu']
    exact inv_mem (part_mem_cong _ hu)
  refine ⟨⟨hh, Subgroup.mem_inf.2 ⟨⟨⟨hh, hpar⟩, hlev, rfl⟩, hcong⟩⟩, ?_⟩
  have ah : a * hh = k * e * y := by
    have c1 : (y * u') * β⁻¹ = β⁻¹ * (y * u') := (comm _ _ (by rw [map_inv, Tβ]) Tcc).symm
    have c2 : (y * u') * e = e * (y * u') := (comm _ _ Te Tcc).symm
    calc a * hh = k * β * (y * u') * β⁻¹ * e * u'⁻¹ := by rw [a_eq, hhdef]; group
      _ = k * β * β⁻¹ * (y * u') * e * u'⁻¹ := by rw [mul_assoc (k * β) (y * u'), c1, ← mul_assoc]
      _ = k * (y * u') * e * u'⁻¹ := by rw [mul_inv_cancel_right]
      _ = k * e * (y * u') * u'⁻¹ := by rw [mul_assoc k (y * u'), c2, ← mul_assoc]
      _ = k * e * y := by group
  show a * hh ∈ _
  rw [ah]
  refine Set.mem_iUnion₂.2 ⟨i, hi1, Set.mem_iUnion₂.2 ⟨j, hj2, Set.mem_mul.2 ⟨k * e, Set.mem_mul.2 ⟨k, hk, e, ⟨_, hs, rfl⟩, rfl⟩, y, rfl, rfl⟩⟩⟩
end cptSec

end ArtinAllFieldsProofs.FineGroupModule
