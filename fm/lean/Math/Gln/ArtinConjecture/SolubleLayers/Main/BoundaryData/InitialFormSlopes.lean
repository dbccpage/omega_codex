import Gln.ArtinConjecture.SolubleLayers.Main.BoundaryData.Fields
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Slope
import Gln.ArtinConjecture.SolubleLayers.PadicPeriods.Embeddings
noncomputable section
namespace ArtinSoluble.Main.BoundaryDataConstruction
open R.Construct P.Slope
open PadicHodge (Γ Qp)
open FrobeniusInertiaGalois₂ (Fld Gal mem_Gal Gal_anti isOpen_Gal)
open ArtinGalois.Data (I1 I2 I3 I4 I5 I6 I7 I8 I9 AuxiliaryFieldDatum LieOverSamePlace)
variable {p : ℕ} [Fact p.Prime] {d1 : I1} {d2 : I2 d1} {d3 : I3 p d1 d2} {d4 : I4 d3} {d5 : I5 d4} {d6 : I6 d5}
  {d7 : I7 d6} {d8 : I8 d7} {d9 : I9 d8} {d10 : AuxiliaryFieldDatum d9} {S : R.Setting p} {Bz : Z.Base p} {g : GQ} {s : Γ p}

variable (d8 Bz g) in
def vertex (a : Fin p) : PadicHodge.LRep p 1 := fun s => d8.ψ ((d8.s a)⁻¹ * Bz.loc g s * d8.s a)

variable (d8 Bz g) in
def weight (a : Fin p) (s : Γ p) : ℤ := d8.w ((s : Qp p →+* Qp p).comp (Bz.emb (g * d8.s a)))

theorem res_eq (g s) : DworkFamily.St.res (Bz.emb g) s = Bz.loc g s := (congrFun (Bz.loc_eq_res g) s).symm
theorem loc_dec (Bz : Z.Base p) (g s) : Bz.loc g s ∈ DworkFamily.St.DecompositionGroupAt (Bz.inducedPlace g).ideal :=
  (Bz.inducedPlace g).D_eq.le ((Bz.mem_D_inducedPlace g).2 ⟨s, rfl⟩)
theorem mem_locR_iff_loc_mem_galois {k : Fld} : s ∈ DworkFamily.St.localGaloisSubgroup (Bz.emb g) k (Bz.inducedPlace g).ideal ↔ Bz.loc g s ∈ Gal k := by
  rw [DworkFamily.St.localGaloisSubgroup, Subgroup.mem_comap, res_eq]; exact and_iff_right (loc_dec ..)
theorem samePl_mul {k : Fld} {t : GQ} (ht : t ∈ Gal k) : LieOverSamePlace k (Bz.inducedPlace (g * t)).ideal (Bz.inducedPlace g).ideal :=
  samePl_iff.2 ⟨_, inv_mem ht, (Bz.inducedPlace_mul g t).symm⟩

theorem emb_eq (h : LieOverSamePlace d2.E (Bz.inducedPlace g).ideal d3.P) (x) (hx : x ∈ d2.E) : Bz.emb g x = d3.j x := by
  obtain ⟨g₀, e⟩ := Bz.emb_bijective.2 d3.j
  rw [show d3.P = (Bz.inducedPlace g₀).ideal from Ideal.ext fun x => (d3.hP x).trans (by rw [← e]; exact (Bz.ind_inducedPlace g₀ x).symm)] at h
  obtain ⟨t, ht, et⟩ := samePl_iff.1 h
  obtain ⟨s, rfl⟩ := (Bz.inducedPlace_eq_iff (g₀ * t⁻¹) g).1 (by rw [Bz.inducedPlace_mul, inv_inv, et])
  have o := isOver (Bz.char_inducedPlace (g₀ * t⁻¹))
  rw [mul_assoc, Bz.emb_mul, e, mem_Gal.1 (mul_mem (inv_mem ht) (mem_sup.1 (mem_Gal.2 (d3.split _ o.1 o.2 _ (loc_dec Bz _ s) 1))).1) x hx]

theorem loc_mul_mem_galois_kM (c6 : d6.Claims) (hs : Bz.loc g s ∈ Gal d7.kk) (a) : Bz.loc (g * d8.s a) s ∈ Gal d7.frakKCompositumM := by
  have : Bz.loc (g * d8.s a) s ∈ Gal d7.kk := by
    rw [Bz.loc_mul_left]; exact mul_mem (mul_mem (inv_mem (d8.cos.1 a)) hs) (d8.cos.1 a)
  obtain ⟨m1, m2, -⟩ := mem_gal_iff_cocycle_zero_and_quadChar_one.1 (mem_Gal.2 (c6.2.1 _ (isOver (Bz.char_inducedPlace (g * d8.s a))) _
    ⟨loc_dec Bz _ s, Gal_anti (field_le_largerField d7) (mem_sup.1 this).2⟩))
  exact mem_sup.2 ⟨this, (d6.hM _).2 ⟨m1, m2⟩⟩

namespace Hyp
variable (h : Hyp d10 S Bz g)
include h

theorem loc_mem_galois_of_mem_locSub (hs : s ∈ Bz.locSub g S.K) : Bz.loc g s ∈ Gal d7.kk :=
  Gal_anti (sup_le_sup_left h.inOmega.kkp_le_field _) (h.loc_mem_decomposition_inf_galois hs).2

theorem crys (a) : PadicHodge.Crys (Bz.locSub g S.K) (vertex d8 Bz g a) := by
  have := (d9.large.2.2.1 _ (isOver (Bz.char_inducedPlace g)) _ (Bz.ind_inducedPlace g) a).1
  refine ((PadicHodge.local_admissibility_laws p).res 1 _ _ _ _ 1 1 (Bz.isOpen_locSub g S.K) (fun s hs => ?_) fun s _ => ?_).1 this
  · rw [inv_one, one_mul, mul_one]; exact mem_locR_iff_loc_mem_galois.2 (h.loc_mem_decomposition_inf_galois hs).2
  · simp [vertex, DworkFamily.St.pullbackToLocalGalois, res_eq]

theorem hasHodgeTate_vertex (c6 : d6.Claims) (a s) : PadicHodge.HasHT (Bz.locSub g S.K) (vertex d8 Bz g a) s {-weight d8 Bz g a s} := by
  obtain ⟨-, -, -, -, -, ht⟩ := d8.hψ.2.2.2.2 _ (isOver (Bz.char_inducedPlace (g * d8.s a))) _ (Bz.ind_inducedPlace _)
    (emb_eq ((samePl_mul (mem_sup.1 (mem_sup.1 (mem_sup.1 (d8.cos.1 a)).1).1).1).trans h.place))
  have le := fun s (hs : s ∈ Bz.locSub g S.K) => mem_locR_iff_loc_mem_galois.2 (loc_mul_mem_galois_kM (d8 := d8) c6 (h.loc_mem_galois_of_mem_locSub hs) a)
  refine ((((PadicHodge.local_admissibility_laws p).res 1 (DworkFamily.St.localGaloisSubgroup (Bz.emb (g * d8.s a)) d7.frakKCompositumM (Bz.inducedPlace (g * d8.s a)).ideal) _
    (DworkFamily.St.pullbackToLocalGalois (Bz.emb (g * d8.s a)) d8.ψ) _ 1 1 (Bz.isOpen_locSub g S.K) (by simpa using le) fun s _ => ?_).2.2.2.1
    ⟨⟨Subgroup.isOpen_mono le (Bz.isOpen_locSub g S.K), fun x hx y hy => ?_, ?_⟩, fun s => ⟨{-weight d8 Bz g a s}, ?_⟩⟩).2 s _).1 (ht s)
  · simp [vertex, DworkFamily.St.pullbackToLocalGalois, res_eq, Bz.loc_mul_left]
  · rw [DworkFamily.St.pullbackToLocalGalois, map_mul]; exact d8.hψ.1.1 _ hx.2 _ hy.2
  · exact d8.hψ.1.2.comp ((PadicHodge.trans p).inj (Bz.emb (g * d8.s a))).2.1.continuousOn fun _ hx => hx.2
  · constructor <;> first | rfl | exact ht s

theorem r0_eq (c6 : d6.Claims) (hs : s ∈ Bz.locSub g S.K) :
    (d8.r0 (Bz.loc g s)).val = .diagonal fun a => (chr (vertex d8 Bz g a) s : Qp p) := by
  have m : ∀ a, (d8.s a)⁻¹ * Bz.loc g s * d8.s a ∈ DworkFamily.St.Gal d7.frakKCompositumM := fun a => by
    rw [← Bz.loc_mul_left]; exact loc_mul_mem_galois_kM c6 (h.loc_mem_galois_of_mem_locSub hs) a
  have key : ∀ (A B : Matrix (Fin p) (Fin p) (Qp p)) {_ : Decidable (IsUnit A)}, A = B → IsUnit B →
      (if h : IsUnit A then h.unit else 1).val = B := by rintro A _ _ rfl h; simp [h]
  refine key _ _ (Matrix.ext fun a b => ?_) (Matrix.isUnit_diagonal.2 (Pi.isUnit_iff.2 fun _ => Units.isUnit _))
  obtain rfl | ne := eq_or_ne a b
  · simp [m, val_chr, vertex]
  rw [Matrix.diagonal_apply_ne _ ne]
  exact if_neg fun k => ne (d8.cos.2.1 a b (by simpa [mul_assoc] using mul_mem (inv_mem (m a)) k))

theorem weights (s) : Function.Injective (weight d8 Bz g · s) ∧ (∀ a, |weight d8 Bz g a s| ≤ d3.b * d4.κ) ∧
    ∃ a, weight d8 Bz g a s = d3.b * d4.κ ∧ ∀ a, (d4.κ : ℤ) ∣ weight d8 Bz g a s := by
  have ind := Bz.ind_inducedPlace (g * Bz.loc g s)
  rw [(Bz.inducedPlace_eq_iff g _).2 ⟨s, rfl⟩] at ind
  have e : Finset.univ.val.map (weight d8 Bz g · s) = _ := d8.dist _ (isOver (Bz.char_inducedPlace g)) (two_places h.place)
    ((s : Qp p →+* Qp p).comp (Bz.emb g)) fun x => (ind x).trans (by rw [Bz.emb_mul, Bz.emb_loc]; rfl)
  have mem : ∀ x, (∃ a, weight d8 Bz g a s = x) ↔ ∃ j : ℤ, |j| ≤ d3.b ∧ j * d4.κ = x := fun x => by
    simpa [ArtinGalois.Data.stepWeights, abs_le] using congrArg (x ∈ ·) e
  choose j hj ej using fun a => (mem _).1 ⟨a, rfl⟩
  refine ⟨Fintype.nodup_map_univ_iff_injective.1 (e ▸ (Finset.nodup _).map (mul_left_injective₀ (by simp [d4.pos.ne']))),
    fun a => ?_, ((mem _).2 ⟨d3.b, by simp, rfl⟩).imp fun _ h => ⟨h, fun a => Dvd.intro_left _ (ej a)⟩⟩
  rw [← ej, abs_mul, Nat.abs_cast]; gcongr; exact hj a

theorem low_or_top (sp : d8.Spread) (a) : (∀ s, weight d8 Bz g a s = -(d3.b * d4.κ)) ∨ ∃ s, weight d8 Bz g a s = d3.b * d4.κ := by
  have top : (∃ σ, DworkFamily.St.Ind σ (Bz.inducedPlace (g * d8.s a)).ideal ∧ d8.w σ = d3.b * d4.κ) → ∃ s, weight d8 Bz g a s = d3.b * d4.κ :=
    fun ⟨σ, i, e⟩ => ((PadicHodge.trans p).conj _ _ σ (Bz.ind_inducedPlace _) i).imp fun s hs => (congrArg d8.w (RingHom.ext hs)).symm.trans e
  have o := fun g => isOver (Bz.char_inducedPlace g)
  obtain h0 | h1 := two_places h.place
  swap; exact .inr (top (sp.2 _ (o g) h1 _ (o _) (samePl_mul (d8.cos.1 a))))
  obtain ⟨Pv, -, -, lo, hi⟩ := sp.1 _ (o g) h0
  refine (em (LieOverSamePlace d7.frakKCompositumM (Bz.inducedPlace (g * d8.s a)).ideal Pv)).imp (fun k s => lo _ _ (fun x => ?_) k)
    fun k => top (hi _ (o _) (samePl_mul (d8.cos.1 a)) k)
  exact (Bz.ind_inducedPlace _ x).trans (iff_of_eq (congrArg (· < (1 : ℝ)) (spectralNorm_eq_of_equiv s _)))

theorem exists_seed (c6 : d6.Claims) (sp : d8.Spread) : ∃ V : ArtinSoluble.P.Seed p (2 * d7.n0) p, V.H = Bz.locSub g S.K ∧ (∀ τ, V.k τ = d3.b * d4.κ) ∧
    (∀ s ∈ V.H, (d8.r0 (Bz.loc g s)).val = V.mat s) ∧ (∀ i, ArtinSoluble.P.TorsFree V.H (V.ψ i)) ∧ V.upᶜ.card ≤ 1 := by
  have : NeZero (2 * d7.n0) := ⟨by simp [d7.n0p.ne_zero]⟩
  obtain ⟨deg, sj, mul, ov⟩ : ∃ deg : Γ p → ZMod (2 * d7.n0), Function.Surjective deg ∧ (∀ s t, deg (s * t) = deg s + deg t) ∧
      ∀ s τ, ArtinSoluble.P.Over _ s τ ↔ deg s = τ :=
    let ⟨d, a, b⟩ := ArtinSoluble.P.exists_overHom p (2 * d7.n0); ⟨fun s => (d s).toAdd, a, d.map_mul, b⟩
  have o := Bz.isOpen_locSub g S.K
  have ext := fun s (hs : s ∈ Bz.locSub g S.K) => (loc_mem h.c7 h.place s).1 (h.loc_mem_galois_of_mem_locSub hs)
  choose k hk using fun a => (Function.factorsThrough_iff (f := deg) (weight d8 Bz g a)).1 fun s t e => by
    obtain ⟨t, rfl⟩ := mul_left_surjective s t
    refine d8.weightEqOfRestrictEq _ _ fun x hx => congrArg s (.trans ?_ (Bz.emb_loc _ t x))
    rw [mem_Gal.1 (loc_mul_mem_galois_kM c6 ((loc_mem h.c7 h.place t).2 (by simpa [ov, mul] using e)) a) x hx]
  have ht := h.hasHodgeTate_vertex c6
  have ws := h.weights
  have lt := h.low_or_top sp
  simp only [hk, Function.comp, abs_le] at ht ws lt
  have wt : ∀ a s, ArtinSoluble.P.wt (chr (vertex d8 Bz g a)) s = k a (deg s) := fun a s => by
    simpa using ArtinSoluble.P.weight_eq_neg_of_hodgeTateWeight o (isChar (h.crys a).1) (fun s _ => (val_chr s).symm) (ht a s)
  obtain ⟨up, hup⟩ : ∃ up : Finset (Fin p), ∀ a, a ∈ up ↔ ∃ s, k a (deg s) = d3.b * d4.κ := (Set.toFinite {a | ∃ s, k a (deg s) = d3.b * d4.κ}).exists_finset
  have lo := fun a (ha : a ∉ up) => (lt a).resolve_right (mt (hup a).2 ha)
  choose! top htop using fun a => (hup a).1
  refine ⟨{
    H := Bz.locSub g S.K, isExt := ⟨o, ext⟩, ψ := fun a => chr (vertex d8 Bz g a)
    isChar := fun a => isChar (h.crys a).1, crys := fun a => isCrys (h.crys a)
    up, up_ne := (ws 1).2.2.imp fun a e => (hup a).2 ⟨1, e.1⟩
    kv := k, k := fun _ => d3.b * d4.κ, top := fun a => deg (top a)
    S1 := fun i hi j hj s τ e => ⟨_, ?_, wt i s⟩
    S2_wt := fun i _ s τ e => (ov s τ).1 e ▸ wt i s
    S2_max := sj.forall.2 fun s => ⟨(ws s).2.2.imp fun a e => ⟨(hup a).2 ⟨s, e.1⟩, e.1⟩, Set.forall_mem_image.2 fun a _ => ((ws s).2.1 a).2⟩
    S2_top := htop
    S3 := fun i j => alwaysGeneric (a := (-k i ·)) (b := (-k j ·)) sj mul (fun s hs => (ov s 0).1 (ext s hs))
      (h.crys i) (h.crys j) (ht i) (ht j) ?_ }, rfl, fun _ => rfl, fun _ => h.r0_eq c6, fun a s hs fin => ?_, Finset.card_le_one.2 fun a ha b hb =>
    (ws 1).1 ((lo a (Finset.mem_compl.1 ha) 1).trans (lo b (Finset.mem_compl.1 hb) 1).symm)⟩
  · rw [← (ov s τ).1 e]
    exact ((lo i hi s).trans_le ((ws s).2.1 j).1).lt_of_ne fun e => hi (((ws s).1 e).symm ▸ hj)
  · have κ4 : 4 ∣ d4.κ := .trans ⟨d3.b ^ 2 + d3.b, Nat.sub_eq_of_eq_add ((congrArg (· ^ 2) d3.hb).trans (by ring))⟩ d4.dvd
    have four : ∀ a, 4 ∣ ∑ τ, k a τ := fun a => Finset.dvd_sum (sj.forall.2 fun s _ =>
      (Int.natCast_dvd_natCast.2 κ4).trans ((ws s).2.2.choose_spec.2 a))
    have := four i; have := four j; have := d7.n0p.eq_two_or_odd; have := d7.p_lt_n0; have := d3.ge7
    simp [Finset.sum_add_distrib]; omega
  obtain ⟨m, m0, e⟩ := fin.exists_pow_eq_one
  have : vertex d8 Bz g a s = 1 := (d9.large.2.2.1 _ (isOver (Bz.char_inducedPlace g)) _ (Bz.ind_inducedPlace g) a).2 _ (h.loc_mem_decomposition_inf_galois hs) m m0 (by
    ext i j
    rw [Subsingleton.elim i 0, Subsingleton.elim j 0]
    exact (val_chr (α := vertex d8 Bz g a ^ m) s).symm.trans (congrArg Units.val ((map_pow Matrix.GeneralLinearGroup.det _ m).trans e)))
  simp [chr, this]

end Hyp
end ArtinSoluble.Main.BoundaryDataConstruction
