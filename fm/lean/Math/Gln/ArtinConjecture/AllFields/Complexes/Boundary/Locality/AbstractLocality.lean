import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.ThomIsomorphism
import Gln.ArtinConjecture.AllFields.Complexes.Boundary.Locality.ThreeBlockGroup
import Gln.ArtinConjecture.AllFields.Complexes.KroneckerClass.Affine.Monic.TorusCycle
noncomputable section
open scoped Classical
open Function Topology
namespace ArtinAllFields.Bd.Loc
open Matrix Kron AffPar
open Kron.AffineCocycles (sumRat)
open Ch (vanish)
open Cx (Af Pl idem integ IsAdic)
open Cx.Lc hiding idem_compl
open ArtinSoluble.Z.K (cob cob_map cob_add cob_mul)
variable {p d g : ℕ} {K R J J₂ J' Q H Γ : Type} [Field K] [NumberField K] [CommRing R] [Fintype J] [DecidableEq J] [Fintype J₂] [DecidableEq J₂]
  [Fintype J'] [DecidableEq J'] {P : Set (Pl K)} {χ : Kˣ →* R} {e : J₂ ⊕ J' ≃ J} {lo : Set J'} [Group Γ]

theorem secondCountable : SecondCountableTopology (J → Af K) := by
  have : Countable K := (Module.finBasis ℚ K).equivFun.injective.countable
  have := TopologicalSpace.SeparableSpace.of_denseRange _ (ArtinSoluble.Z.K.Ad.dense_diag (k := K) (n := J))
  have := (ArtinSoluble.Z.K.Ad.hasBasis_box (0 : J → Af K)).isCountablyGenerated
  exact Cx.Adic.secondCountable _

variable (K e) in
theorem homeo_sumVec : IsHomeomorph (sumVec e : _ → J → Af K) :=
  ((AffineCocycles.split e).toHomeomorphOfIsInducing (AffineCocycles.homeo_split (E := K) e).isInducing).symm.isHomeomorph

theorem exists_ret (L : Subgroup Γ) : ∃ r : Γ → L, r 1 = 1 ∧ ∀ (γ : L) x, r (γ * x) = γ * r x := by
  obtain ⟨T, h, m⟩ := L.exists_isComplement_right 1
  exact ⟨fun x => (h.equiv x).1, congrArg Prod.fst (h.equiv_one L.one_mem m), fun γ x => congrArg Prod.fst (h.equiv_mul_left γ x)⟩

def ret (L : Subgroup Γ) : Γ → L := (exists_ret L).choose
theorem ret_mul {L : Subgroup Γ} (γ : L) (x) : ret L (γ * x) = γ * ret L x := (exists_ret L).choose_spec.2 γ x
theorem ret_val {L : Subgroup Γ} (γ : L) : ret L γ = γ := by simpa [show ret L 1 = 1 from (exists_ret L).choose_spec.1] using ret_mul γ 1

theorem mem_lev_empty (a : AffPar K e lo) : a ∈ lev K e lo ∅ := mem_lev.2 (by simp)

theorem det_tri (γ : Par K e lo) : γ.1.det = (mid γ).det * (out γ).det := by
  have c (k) (γ : Par K e lo) : (cutHom k γ).1.det = γ.1.det := Units.ext <| (Par.tri _).det.trans <| .trans (Finset.prod_congr rfl fun a _ =>
    congrArg det (Matrix.ext fun i j => if_pos (by rw [half, half, i.2, j.2]))) (Par.tri γ).det.symm
  have : (cutHom 2 (cutHom 1 γ)).1 = directSumGL e (mid (cutHom 2 (cutHom 1 γ))) (out (cutHom 2 (cutHom 1 γ))) :=
    eq_sumGL (kill_spec 2 (kill_spec 1 (mem_lev_empty (ofPar γ))).1).1 (by simp) (by simp)
  rw [← c 1, ← c 2, this, AffineCocycles.det_sum]
  simp only [mid_cutHom, out_cutHom]

def mv (t : Rat K J) (γ : GL J K) (v : Vx K J) : Vx K J := (actVx γ v.1, t + actRat γ v.2)

variable (P) in
theorem homeo_mv (t : Rat K J) (γ : GL J K) : IsHomeomorph (pt P t + act P γ ·) := ((actHomeo P γ).trans (.addLeft _)).isHomeomorph

theorem allowed_map {V : Type} {φ : V → Vx K J} (h : ∀ u v, (φ u).2 ∈ along (φ v).1.2) (s : List V) : (aff J P χ).allowed (s.map φ) :=
  List.forall_mem_map.2 fun u _ => List.forall_mem_map.2 fun v _ => AffineCocycles.along_sub (h u v) (h v v)

theorem supp_map {V : Type} {φ : V → Vx K J} (h : ∀ u v, (φ u).2 ∈ along (φ v).1.2) {s : List V} (ne : s ≠ []) :
    (aff J P χ).supp (s.map φ) ⊆ stable P (s.map fun v => (φ v).1.2) := fun y m =>
  sub_add_cancel y (pt P (φ (s.head ne)).2) ▸ AffineCocycles.stable_add (by simpa only [List.map_map, comp_def] using m _ (List.mem_map_of_mem (s.head_mem ne)))
    (pt_mem_stable P (List.mem_map_of_mem (f := fun v => (φ v).1.2) (s.head_mem ne)) (h (s.head ne) _))

theorem zero_map {V : Type} {φ : V → Vx K J} (h : ∀ u v, (φ u).2 ∈ along (φ v).1.2) {c} (co : (aff J P χ).IsCochain c) (s : List V) {U}
    (t : IsTest .univ U) (j : Disjoint U (stable P (s.map fun v => (φ v).1.2))) : c (s.map φ) U = 0 := by
  obtain rfl | ne := eq_or_ne s []
  exacts [congrFun co.nil U, co.supp _ U (allowed_map h s) t (j.mono_right (supp_map h ne))]

theorem sym_map {V : Type} {φ : V → Vx K J} (h : ∀ u v, (φ u).2 ∈ along (φ v).1.2) {c} (co : (aff J P χ).IsCochain c) {t γ} {f : V → V}
    (hf : ∀ v, φ (f v) = mv t γ (φ v)) (s : List V) {U} (u : IsTest .univ U) :
    χ γ.det * c ((s.map f).map φ) ((pt P t + act P γ ·) '' U) = c (s.map φ) U := by
  rw [← co.sym _ (.inl ⟨γ, rfl⟩) _ U (allowed_map h s) u, List.map_map, List.map_map]
  refine congrArg _ (.trans ?_ (co.sym _ (.inr ⟨t, rfl⟩) _ _ (allowed_map (fun u v => ?_) s) (test_image (actHomeo P γ).isHomeomorph u)))
  · rw [List.map_map, Set.image_image, show φ ∘ f = _ from funext hf]; exact (one_mul _).symm
  · exact (actRat_mem_along γ _ _).2 (h u v)

def vJ (v : AffPar K e lo × LVx K J₂) : Vx K J := ((v.1.g * directSumGL e ((mid v.1.g)⁻¹ * v.2.1) 1, infl e lo v.2.2), sumRat e 0 v.1.t)
def v₂ (v : Γ × LVx K J₂) : Vx K J₂ := (v.2, 0)
def v' (v : AffPar K e lo × LVx K J₂) : Vx K J' := ((out v.1.g, vanish K K loᶜ), v.1.t)

theorem vJ_snd_mem_along (u v : AffPar K e lo × _) : (vJ u).2 ∈ along (vJ v).1.2 := AffineCocycles.along_sum e AffineCocycles.along_zero u.1.mem
theorem v₂_along (u v : Γ × LVx K J₂) : (v₂ u).2 ∈ along (v₂ v).1.2 := AffineCocycles.along_zero
theorem v'_along (u v : AffPar K e lo × _) : (v' u).2 ∈ along (v' v).1.2 := u.1.mem

theorem vJ_mul_smul_eq_mv (a : AffPar K e lo) (v : _ × _) : vJ (a * v.1, a • v.2) = mv (sumRat e 0 a.t) a.g (vJ (e := e) (lo := lo) v) := by
  simp [vJ, mv, smul_eq, actVx, map_infl, actRat_tri _ v.1.mem, AffineCocycles.add_sumRat, mul_assoc]

theorem v'_mul (a : AffPar K e lo) (v : AffPar K e lo × LVx K J₂) : v' (a * v.1, a • v.2) = mv a.t (out a.g) (v' v) := by simp [v', mv, actVx, map_lo]

theorem pt_add_sum (t : Rat K J') (y q) : pt P (sumRat e 0 t) + sumVec e (y, q) = sumVec e (y, pt P t + q) :=
  (AffineCocycles.split e).injective (by simp [AffineCocycles.split_add, AffineCocycles.split_pt])

variable [AddCommGroup Q] [TopologicalSpace Q] [IsTopologicalAddGroup Q] [Group H] [DistribMulAction H Q] [ContinuousConstSMul H Q]

variable (P χ e lo Q H) in
structure Model where
  j : Q →+ J' → Af K
  emb : IsEmbedding j
  range : Set.range j = fibre P lo
  lin : Par K e lo →* H
  χ' : H →* R
  smul : ∀ γ q, j (lin γ • q) = act P (out γ) (j q)
  lin_eq : ∀ γ δ, out γ = out δ → lin γ = lin δ
  char : ∀ γ, χ' (lin γ) = χ (out γ).det

theorem closed_fibre : IsClosed (fibre P lo : Set (J' → Af K)) := by
  rw [show (fibre P lo : Set (J' → Af K)) = {q | ∀ j, _} from Set.ext fun _ => mem_fibre P, Set.setOf_forall]
  exact isClosed_iInter fun j => isClosed_eq (by fun_prop) (by fun_prop)

namespace Model
variable (M : Model Q H P χ e lo)

theorem closed : IsClosedEmbedding M.j := ⟨M.emb, M.range ▸ closed_fibre⟩
theorem mem (q) : M.j q ∈ fibre P lo := M.range.le ⟨q, rfl⟩

def σ (a : AffPar K e lo) (y : J₂ → Af K) : Q := invFun M.j (pt P a.t + shear P a.g y)

theorem j_σ (a y) : M.j (M.σ a y) = pt P a.t + shear P a.g y := invFun_eq (M.range.ge (add_mem (pt_mem P a.mem) (shear_mem P _ y)))

theorem j_σ_zero (a) : M.j (M.σ a 0) = pt P a.t := by simp [j_σ, shear]

theorem comm (a : AffPar K e lo) (y q) :
    pt P (sumRat e 0 a.t) + act P a.g (sumVec e (y, M.j q)) = sumVec e (act P (mid a.g) y, M.j (M.σ a y + M.lin a.g • q)) := by
  rw [act_tri P _ _ (M.mem q), pt_add_sum, map_add, j_σ, M.smul, add_assoc]

def bun : AffineBundleData R (AffPar K e lo) (LVx K J₂) (J₂ → Af K) Q H where
  act a := act P (mid a.g)
  one := by simp
  mul := by simp [act_mul]
  cont _ := continuous_act P _
  χ := χ.comp (GeneralLinearGroup.det.comp (mid.comp linear))
  supp s := stable P (s.map Prod.snd)
  mono le := stable_mono P (List.map_subset _ le)
  eqv a s y := (act_mem_stable_vertex P _ y s).1
  lin := M.lin.comp linear
  χ' := M.χ'
  σ := M.σ
  σ_cont a := M.emb.continuous_iff.2 ((continuous_const.add (continuous_shear P a.g)).congr fun y => (M.j_σ a y).symm)
  σ_mul a b y := by
    have h := M.comm (a * b) y 0
    have : sumRat e 0 (a * b).t = sumRat e 0 a.t + actRat a.g.1 (sumRat e 0 b.t) := by simp [actRat_tri _ b.mem, AffineCocycles.add_sumRat]
    rw [this, pt_add, ← act_pt, mul_g, Subgroup.coe_mul, act_mul, add_assoc, ← act_add, M.comm, M.comm] at h
    simpa using (M.emb.injective (congrArg Prod.snd ((homeo_sumVec K e).injective h))).symm

def amb : M.bun.total.AmbientSpace₂ (J → Af K) :=
  ⟨fun z => sumVec e (z.1, M.j z.2), (homeo_sumVec K e).isClosedEmbedding.comp (IsClosedEmbedding.id.prodMap M.closed),
    fun a z => pt P (sumRat e 0 a.t) + act P a.g z, fun _ => homeo_mv P _ _, fun a z => M.comm a z.1 z.2⟩

def zeroFibreBundle : AffineBundleData R (AffPar K e lo) (LVx K J₂) Unit Q H :=
  ⟨⟨fun _ => id, fun _ => rfl, fun _ _ _ => rfl, fun _ => continuous_id, 1, fun _ => .univ, fun _ => subset_rfl, fun _ _ _ => id⟩,
    M.lin.comp linear, M.χ', fun a _ => M.σ a 0, fun _ => continuous_const, fun a b _ => by simpa [bun] using M.bun.σ_mul a b 0⟩

def zeroFibreAmbient : M.zeroFibreBundle.total.AmbientSpace₂ (J' → Af K) :=
  ⟨fun z => M.j z.2, M.closed.comp (Homeomorph.punitProd Q).isClosedEmbedding, fun a z => pt P a.t + act P (out a.g) z, fun _ => homeo_mv P _ _,
    fun a z => by simp [AffineBundleData.total, zeroFibreBundle, j_σ_zero, M.smul]⟩

theorem χ_eq (a) : M.bun.total.χ a = χ a.g.1.det := by rw [det_tri, map_mul, ← M.char]; rfl
theorem χ₀_eq (a) : M.zeroFibreBundle.total.χ a = χ (out a.g).det := (one_mul _).trans (M.char _)

variable [hp : Fact p.Prime]

theorem kills (k S) : M.bun.Kills p (kill k) (lev K e lo S) where
  act a := congrArg (act P) (mid_cutHom a.g k)
  smul a l := congrArg (actVx · l) (mid_cutHom a.g k)
  χ a := congrArg (χ ·.det) (mid_cutHom a.g k)
  lin a := M.lin_eq _ _ (out_cutHom a.g k)
  comm a b ha hb := log_inj (by rw [log_mul ha hb, log_mul hb ha, add_comm])
  free a ha h := log_inj (smul_right_injective _ (NeZero.ne (p : K)) (by simp only [← log_pow ha, ← log_pow (kill k).map_one, h, one_pow]))
  div _ := exists_root hp.out.ne_zero
  dense y := M.emb.dense_iff.2 fun q => closure_mono (by
    rintro _ ⟨t, m, rfl⟩
    refine ⟨_, ⟨⟨t, m, 1⟩, mem_lev.2 fun _ _ => cut_one _, kill_eq_one.2 (cut_one _), rfl⟩, ?_⟩
    simp [bun, j_σ, shear, show offDiagonalBlock e (1 : Matrix J J K) = 0 by ext; simp [offDiagonalBlock]]) (fibre_le_closure P (M.mem q))

theorem kills₀ (S) : M.zeroFibreBundle.Kills p (kill 0) (lev K e lo S) :=
  have k := M.kills (p := p) 0 S
  ⟨fun _ => rfl, k.smul, fun _ => rfl, k.lin, k.comm, k.free, k.div, fun _ => k.dense 0⟩

variable (κ : Kron p d P χ)

theorem mem_supp (f : Γ →* AffPar K e lo) {s : List (Γ × LVx K J₂)} {y q} (a : y ∈ stable P (s.map (·.2.2)))
    (b : q ∈ stable P (s.map fun _ => vanish K K loᶜ)) : sumVec e (y, q) ∈ (M.amb.site f).supp s := by
  obtain ⟨q, rfl⟩ := M.range.ge (mem_fibre_of_stable P (List.forall_mem_map.2 fun _ _ => rfl) b)
  exact ⟨(y, q), show y ∈ stable P _ by rwa [List.map_map], rfl⟩

theorem co_big : (M.amb.site (.id _)).IsCochain fun s => κ.c J (s.map vJ) where
  nil := (κ.cocycle J).nil
  dist s _ := (κ.cocycle J).dist _ (allowed_map vJ_snd_mem_along s)
  supp s U _ t j := zero_map vJ_snd_mem_along (κ.cocycle J).1 s t <| j.mono_right fun z m => by
    obtain ⟨y, q, rfl⟩ := AffineCocycles.exists_sumVec e z
    have := AffineCocycles.stable_sum e s (·.2.2) (fun _ => vanish K K loᶜ) m
    rw [AffineCocycles.split_sumVec] at this
    exact M.mem_supp _ this.1 this.2
  sym := by
    rintro _ ⟨a, rfl⟩ s U _ t
    exact (congrArg (· * _) (M.χ_eq a)).trans (sym_map vJ_snd_mem_along (κ.cocycle J).1 (vJ_mul_smul_eq_mv a) s t)

theorem co_out : (M.zeroFibreAmbient.site (.id _)).IsCochain fun s => κ.c J' (s.map v') where
  nil := (κ.cocycle J').nil
  dist s _ := (κ.cocycle J').dist _ (allowed_map v'_along s)
  supp s U _ t j := zero_map v'_along (κ.cocycle J').1 s t <| j.mono_right fun z m => by
    obtain ⟨q, rfl⟩ := M.range.ge (mem_fibre_of_stable P (List.forall_mem_map.2 fun _ _ => rfl) m)
    exact ⟨((), q), trivial, rfl⟩
  sym := by
    rintro _ ⟨a, rfl⟩ s U _ t
    exact (congrArg (· * _) (M.χ₀_eq a)).trans (sym_map v'_along (κ.cocycle J').1 (v'_mul a) s t)

theorem closed_map {V : Type} {φ : V → Vx K J} (h : ∀ u v, (φ u).2 ∈ along (φ v).1.2) (s : List V) {U} (t : IsTest .univ U) :
    cob (fun s => κ.c J (s.map φ) U) s = 0 := (cob_map φ (κ.c J · U) s).symm.trans ((κ.cocycle J).closed _ U (allowed_map h s) t)

def c₂ (s : List (Γ × LVx K J₂)) := κ.c J₂ (s.map v₂)

theorem dist₂ (s : List (Γ × LVx K J₂)) : IsDist .univ (c₂ κ s) := (κ.cocycle J₂).dist _ (allowed_map v₂_along s)

theorem co_cup (f : Γ →* AffPar K e lo) (n) {k : List (Γ × LVx K J₂) → Set (J → Af K) → _ → R} (sch : ∀ s U, IsTest .univ U → IsSch .univ (k s U))
    (kd : ∀ s y, IsDist .univ (k s · y)) (supp : ∀ s U y, IsTest .univ U → (∀ q, M.amb.ι (y, q) ∉ U) → k s U y = 0)
    (sym : ∀ γ s U y, IsTest .univ U → M.bun.total.χ (f γ) * k (List.map (fun v => (γ * v.1, f γ • v.2)) s) (M.amb.act (f γ) '' U) (M.bun.act (f γ) y) =
      M.bun.χ (f γ) * k s U y) : (M.amb.site f).IsCochain (fibrewiseCupProduct n (c₂ κ) k) := by
  refine fibrewiseCupProduct_cochain n rfl (fun _ _ _ _ => trivial) (κ.cocycle J₂).nil (dist₂ κ) sch kd (fun s _ t le _ u U W hU j w sub => ?_) ?_
  · refine zero_map v₂_along (κ.cocycle J₂).1 t w (Set.disjoint_left.2 fun y a b => sub a (supp u U y hU fun q m => ?_))
    refine Set.disjoint_left.1 j m ⟨(y, q), show y ∈ stable P ((s.map Prod.snd).map Prod.snd) from stable_mono P ?_ b, rfl⟩
    rw [List.map_map]; exact List.map_subset _ le
  · rintro _ ⟨γ, rfl⟩
    refine ⟨M.amb.homeo _, M.bun.act (f γ), _, (actHomeo P _).isHomeomorph, fun s W w => ?_, fun s U y _ => sym γ s U y⟩
    have := sym_map v₂_along (κ.cocycle J₂).1 (t := 0) (γ := mid (f γ).g) (f := fun v => (γ * v.1, f γ • v.2)) (by simp [v₂, mv, smul_eq]) s w
    simp only [pt_zero, zero_add] at this
    exact this

theorem cob_cup (n) {k : List (Γ × LVx K J₂) → Set (J → Af K) → _ → R} {U} (sch : ∀ s, IsSch .univ (k s U)) (s) :
    cob (fibrewiseCupProduct n (c₂ κ) k · U) s = (-1) ^ (s.length + n) * fibrewiseCupProduct (n + 1) (c₂ κ) (fun s U y => cob (k · U y) s) s U := by
  rw [cob_fibrewiseCupProduct (c := c₂ κ) n (κ.cocycle J₂).nil (dist₂ κ) sch, add_eq_right]
  exact integ_eq_zero (sch _) fun W w _ => closed_map κ v₂_along _ w

section
variable (f : Γ →* AffPar K e lo) (hf : ∀ γ, (f γ).g.1 = directSumGL e (mid (f γ).g) (out (f γ).g))
include hf

theorem levi_image (γ U) : sumVec e ⁻¹' (M.amb.act (f γ) '' U) = Prod.map (M.bun.act (f γ)) (M.zeroFibreAmbient.act (f γ)) '' (sumVec e ⁻¹' U) := by
  obtain ⟨U, rfl⟩ := (homeo_sumVec K e).surjective.image_surjective U
  rw [(homeo_sumVec K e).injective.preimage_image, Set.preimage_eq_iff_eq_image (homeo_sumVec K e).bijective, Set.image_image, Set.image_image]
  refine Set.image_congr' fun ⟨y, q⟩ => ?_
  show _ + act P _ _ = _
  rw [hf, AffineCocycles.act_sum, pt_add_sum]; rfl

theorem levi_prod : ∃ (u : ℤˣ) (h : _), (M.amb.site f).IsCochain h ∧ ∀ (s : List (Γ × LVx K J₂)) U, IsTest .univ U →
    κ.c J ((s.map (Prod.map f id)).map vJ) U = (u : ℤ) * fibrewiseCupProduct (Fintype.card J' * d) (c₂ κ)
      (fun s U y => κ.c J' ((s.map (Prod.map f id)).map v') {x | sumVec e (y, x) ∈ U}) s U + cob (h · U) s := by
  obtain ⟨u, h, co, eq⟩ := κ.prod _ _ _ e
  let φ (v : Γ × LVx K J₂) := (v₂ v, v' (f v.1, v.2))
  have al' {φ : Γ × LVx K J₂ → Vx K J₂ × Vx K J'} (s : List _) (a : ∀ u v, (φ u).1.2 ∈ along (φ v).1.1.2) (b : ∀ u v, (φ u).2.2 ∈ along (φ v).2.1.2) :
      ((aff J₂ P χ).prod (aff J' P χ)).allowed (s.map φ) := by
    constructor <;> rw [List.map_map]
    exacts [allowed_map a s, allowed_map b s]
  have al (s) := al' (φ := φ) s v₂_along fun _ _ => v'_along _ _
  have te {W} (t : IsTest .univ W) : IsTest ((aff J₂ P χ).prod (aff J' P χ)).dom W := t.of_sub fun _ _ => ⟨trivial, trivial⟩
  have dh (s : List _) : IsDist .univ (h (s.map φ)) := (co.dist _ (al s)).mono fun _ _ => ⟨trivial, trivial⟩
  have o := homeo_sumVec K e
  refine ⟨u, fun s U => h (s.map φ) (sumVec e ⁻¹' U), ⟨funext fun _ => congrFun co.nil _, fun s _ => dist_pre o.isClosedEmbedding (dh s),
    fun s U _ t j => ?_, ?_⟩, fun s U t => ?_⟩
  · obtain rfl | ne := eq_or_ne s []
    · exact congrFun co.nil _
    refine co.supp _ _ (al s) (te (test_pre o.isClosedEmbedding t)) ((j.preimage _).mono_right fun z ⟨a, b⟩ => ?_)
    rw [List.map_map] at a b
    exact M.mem_supp f (supp_map v₂_along ne a) (supp_map (φ := Prod.snd ∘ φ) (fun _ _ => v'_along _ _) ne b)
  · rintro _ ⟨γ, rfl⟩ s U _ t
    have t₀ := test_pre o.isClosedEmbedding t
    have t₁ := test_image (e := Prod.map (act P (mid (f γ).g)) id) ((actHomeo P _).isHomeomorph.prodMap .id) t₀
    have t₂ := test_image (e := Prod.map id (act P (out (f γ).g))) (IsHomeomorph.id.prodMap (actHomeo P _).isHomeomorph) t₁
    have a (u v : Γ × _) := (actRat_mem_along (mid (f γ).g) _ _).2 (v₂_along u v)
    have b (u v : Γ × _) := v'_along (f u.1, u.2) (f v.1, v.2)
    rw [← co.sym _ (.inl ⟨_, .inl ⟨mid (f γ).g, rfl⟩, rfl⟩) _ _ (al s) (te t₀), List.map_map]
    dsimp only
    rw [← co.sym _ (.inr ⟨_, .inl ⟨out (f γ).g, rfl⟩, rfl⟩) _ _ _ (te t₁)]
    · dsimp only
      rw [← co.sym _ (.inr ⟨_, .inr ⟨(f γ).t, rfl⟩, rfl⟩) _ _ _ (te t₂)]
      · simp only [M.levi_image f hf, Set.image_image, List.map_map, χ_eq, det_tri, map_mul, one_mul, ← mul_assoc]
        congr 3
        exact funext fun v => Prod.ext (by simp [φ, v₂, smul_eq]) (.trans (by simp [φ]) (v'_mul (f γ) (f v.1, v.2)))
      · simp only [List.map_map]
        exact al' s a fun u v => (actRat_mem_along _ _ _).2 (b u v)
    · simp only [List.map_map]
      exact al' s a b
  · have := fibrewiseCupProduct_of_rect (s := s) (Fintype.card J' * d) (n := Fintype.card J₂ * d) (c' := fun s => κ.c J' ((s.map (Prod.map f id)).map v')) ((u : ℤ) : R) (dist₂ κ)
      (fun _ => (M.co_out κ).dist _ trivial) (fun _ _ => (κ.cocycle J₂).deg _ (by simpa)) (fun _ _ => (κ.cocycle J').deg _ (by simpa))
      (dist_image o ((M.co_big κ).dist (s.map (Prod.map f id)) trivial)) dh (fun W W' w w' => ?_) (test_pre o.isClosedEmbedding t)
    · rwa [o.surjective.image_preimage] at this
    have := eq _ W W' (al s) w w'
    have k : vJ ∘ Prod.map f id = sumVertex e ∘ φ := funext fun v => Prod.ext (Prod.ext (by
      show (f v.1).g.1 * directSumGL e ((mid (f v.1).g)⁻¹ * v.2.1) 1 = directSumGL e v.2.1 (out (f v.1).g)
      rw [hf, AffineCocycles.mul_directSumGL, mul_inv_cancel_left, mul_one]) rfl) rfl
    simp only [cob_map, ← List.map_take, ← List.map_drop, List.map_map, k] at this ⊢
    exact this

theorem levi_cup (n) {b} (co : (M.zeroFibreAmbient.site f).IsCochain b) : (M.amb.site f).IsCochain (fibrewiseCupProduct n (c₂ κ) fun s U y => b s {x | sumVec e (y, x) ∈ U}) := by
  have o := (homeo_sumVec K e).isClosedEmbedding
  have te {U} (t : IsTest .univ U) (y) : IsTest .univ {x | sumVec e (y, x) ∈ U} := test_slice (test_pre o t) y
  refine M.co_cup κ f n (fun s U t => isSchwartz_measure_fibre (fun _ => (co.dist s trivial).empty) (fun _ _ => .const _) (test_pre o t))
    (fun s y => dist_pre o (dist_slice (co.dist s trivial) y)) (fun s U y t h => co.supp s _ trivial (te t y) (Set.disjoint_right.2 ?_)) fun γ s U y t => ?_
  · rintro _ ⟨z, -, rfl⟩; exact h z.2
  · rw [← co.sym _ ⟨γ, rfl⟩ s _ trivial (te t y), ← mul_assoc]
    dsimp only
    rw [χ₀_eq, ← M.char]
    congr 2
    ext x
    refine (Set.ext_iff.1 (M.levi_image f hf γ U) _).trans ?_
    simp [(show Injective (M.bun.act (f γ)) from act_injective P _).eq_iff]
end

variable [TopologicalSpace H] [T2Space Q] {tr : List (Q × H) → Set Q → R}

variable (tr) in
def along (s : List (AffPar K e lo × LVx K J₂)) (U : Set (J → Af K)) (y : J₂ → Af K) : R := tr (s.map fun v => M.bun.fr y v.1) {q | M.amb.ι (y, q) ∈ U}

variable (tr) in
def trace (s : List (GL J K)) (y : J₂ → Af K) : Set Q → R := tr (s.map fun γ => M.bun.fr y (ofPar (ret _ γ)))

theorem isSchwartz_along_trace (h : IsTr g M.χ' tr) (s) {U} (t : IsTest .univ U) : IsSch .univ (M.along tr s U) :=
  Loc.isSchwartz_measure_fibre (fun _ => (h.dist _).empty) (fun _ => AffineBundleData.fr_smooth (B := M.bun) h Prod.fst s) (test_pre M.amb.emb t)

variable (g tr) in
def Periods (u : R) : Prop := ∀ (t : Fin g → Rat K J') (v : Fin g → Q) U, IsTest .univ U →
  (∀ i, t i ∈ Kron.along (vanish K K loᶜ) ∧ (pt P (t i) + ·) '' U = U) → (∀ i, M.j (v i) = pt P (t i)) →
    kuhn (tr · (M.j ⁻¹' U)) (fun I => (∑ i ∈ I, v i, 1)) = u * kuhn (κ.c J' · U) fun I => ((1, vanish K K loᶜ), ∑ i ∈ I, t i)

variable [NeZero g] {ε : Q →+ Fin g → ℚ_[p]} (h : IsTr g M.χ' tr) (ad : IsAdic p ε) (nil : IsNilpotent (p : R)) (per : Period g tr 1)
  (hg : g = Fintype.card J' * d)
include h ad nil per hg

theorem on_levi {S} (h₁ : 1 ∈ S) (h₂ : 2 ∈ S) : ∃ (r : R) (u : ℤˣ), M.Periods g κ (fun s U => r * tr s U) (u : ℤ) ∧
    (M.amb.site (lev K e lo S).subtype).IsExact fun s U => 1 * κ.c J ((s.map (Prod.map Subtype.val id)).map vJ) U +
      -1 * fibrewiseCupProduct g (c₂ κ) (M.along fun s U => r * tr s U) (s.map (Prod.map Subtype.val id)) U := by
  have hf (a : lev K e lo S) := eq_sumGL a.2 h₁ h₂
  obtain ⟨u, x, cx, ex⟩ := M.levi_prod κ (lev K e lo S).subtype hf
  obtain ⟨r, b, cb, eb⟩ := AffineBundleData.rigid (B := M.zeroFibreBundle) h ad nil per (M.kills₀ S) M.zeroFibreAmbient (M.co_out κ) fun s _ _ => closed_map κ v'_along s
  rw [← hg] at ex
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_one_of_ne_zero (NeZero.ne g)
  refine ⟨(u : ℤ) * r, u, fun t v U hU fix hv => ?_, _,
    AffineCocycles.cochain_comb cx (M.levi_cup κ _ hf g cb) 1 ((u : ℤ) * (-1) ^ (Fintype.card J₂ * d + (g + 2) + g)), fun s U _ t => ?_⟩
  · open scoped Pointwise in
    let L := (alongSub (vanish K K loᶜ)).toAddSubgroup ⊓ (AddAction.stabilizer (J' → Af K) U).comap (ptHom P)
    let τ (a : L) : lev K e lo S := ⟨⟨a, a.2.1, 1⟩, mem_lev.2 fun _ _ => cut_one _⟩
    let t' (i) : L := ⟨t i, fix i⟩
    have z := MonicAffineCocycles.tor_cob (h := fun s : List L => b (s.map fun a => (τ a, 1, ⊥)) U) (fun a s => by
      have : M.zeroFibreAmbient.act (τ a) '' U = U := .trans (Set.image_congr' (by simp [zeroFibreAmbient, τ, ptHom])) a.2.2
      rw [← cb.sym _ ⟨τ a, rfl⟩ (s.map _) U trivial hU]
      simp only [Subgroup.coe_subtype, this, χ₀_eq, List.map_map, comp_def, smul_eq, show (τ a).1.g = 1 from rfl, map_one, actVx_one, one_mul,
        show ∀ x, τ (a + x) = τ a * τ x from fun x => by ext : 2 <;> simp [τ]]) t'
    have := kuhn_congr (v := fun I => (τ (∑ i ∈ I, t' i), 1, ⊥)) fun s l _ => eb s U l hU
    rw [MonicAffineCocycles.tor, ← funext (cob_map _ (b · U)), kuhn_map] at z
    simp only [kuhn_add, List.map_map] at this
    rw [z, add_zero, kuhn_const_mul, kuhn_map _ _ (κ.c J' · U), kuhn_map _ _ (tr · _)] at this
    rw [kuhn_const_mul, mul_assoc]
    refine congrArg _ (.trans (congrArg _ (congrArg _ (funext fun I => ?_))) (this.symm.trans (congrArg _ (funext fun I => by simp [v', τ, t']))))
    refine Prod.ext (M.emb.injective (.trans ?_ (M.j_σ_zero _).symm)) M.lin.map_one.symm
    simp only [map_sum, hv, τ, AddSubgroup.val_finset_sum]
    exact (map_sum (ptHom P) t I).symm
  have t₀ := test_pre (homeo_sumVec K e).isClosedEmbedding t
  have sb (s) : IsSch .univ fun y => b s {x | sumVec e (y, x) ∈ U} := Loc.isSchwartz_measure_fibre (fun _ => (cb.dist s trivial).empty) (fun _ _ => .const _) t₀
  have ex := ex s U t
  simp only [Subgroup.coe_subtype] at ex ⊢
  rw [cob_add, cob_mul, cob_mul, cob_cup κ g sb, ex]
  simp only [fibrewiseCupProduct, List.length_map, ← List.map_take, ← List.map_drop, show ∀ s : List (lev K e lo S × LVx K J₂),
    c₂ κ (s.map (Prod.map Subtype.val id)) = c₂ κ s from fun s => congrArg _ List.map_map]
  by_cases l : s.length = Fintype.card J₂ * d + (g + 2)
  swap
  · rw [c₂, (κ.cocycle J₂).deg _ (by simp; omega)]; simp
  have eb (y) := eb (s.drop (s.length - (g + 1 + 1))) {x | sumVec e (y, x) ∈ U} (by simp; omega) (test_slice t₀ y)
  generalize s.drop _ = w at eb
  have al (a : R) : M.along (fun s U => a * tr s U) (w.map (Prod.map Subtype.val id)) U =
      fun y => a * tr (w.map fun v => M.zeroFibreBundle.fr default v.1) {q | M.zeroFibreAmbient.ι (default, q) ∈ {x | sumVec e (y, x) ∈ U}} := by
    ext y
    rw [along, List.map_map]
    congr 3
    refine funext fun v => Prod.ext (M.emb.injective ((M.j_σ v.1 _).trans (.trans (add_eq_left.2 ?_) (M.j_σ_zero v.1).symm))) rfl
    generalize M.bun.act _ y = y
    have := act_tri P v.1.1.g y (zero_mem _)
    rw [hf, AffineCocycles.act_sum] at this
    simpa using (congrArg Prod.snd ((homeo_sumVec K e).injective this)).symm
  have sa := al r ▸ M.isSchwartz_along_trace (h.mul r) _ t
  have sm := integ_smul (dist₂ κ (s.take (s.length - (g + 1)))) sa ((u : ℤ) : R)
  rw [al]
  simp only [eb, mul_assoc, smul_eq_mul] at sm ⊢
  rw [integ_add (dist₂ κ _) sa (cob_integ (dist₂ κ s) sb w).1, sm, ← l]
  rcases neg_one_pow_eq_or R (s.length + g) with n | n <;> rw [n] <;> ring

theorem locality : ∃ (r : R) (u : ℤˣ), M.Periods g κ (fun s U => r * tr s U) (u : ℤ) ∧
    (triSite P χ e lo).IsExact (defect e lo g M.j (M.trace fun s U => r * tr s U) (κ.c J) (κ.c J₂)) := by
  have := secondCountable (K := K) (J := J₂)
  obtain ⟨r, u, pe, ex⟩ := M.on_levi κ h ad nil per hg (S := insert 2 (insert 1 ∅)) (by simp) (by simp)
  refine ⟨r, u, pe, ?_⟩
  have k := h.mul r
  generalize (fun s U => r * tr s U) = T at k ex
  have co := AffineCocycles.cochain_comb (M.co_big κ) (M.co_cup κ (.id _) g (k := M.along T) (fun s _ => M.isSchwartz_along_trace k s)
    (fun s y => dist_pre M.amb.emb (dist_slice (k.dist _) y)) (fun s U y _ z => by simp [along, z, (k.dist _).empty])
    fun γ s U y t => by rw [along, List.map_map]; exact AffineBundleData.along_eqv k M.amb Prod.fst s γ y t) 1 (-1)
  have step (n S) := AffineBundleData.exact_of_exact (B := M.bun) h ad nil per (M.kills n S) M.amb co (fun s U _ t => by
    have z (s y) : cob (M.along T · U y) s = 0 := (cob_map _ (T · _) s).symm.trans (k.closed _ _ (test_slice (test_pre M.amb.emb t) y))
    rw [cob_add, cob_mul, cob_mul, closed_map κ vJ_snd_mem_along s t, cob_cup κ g fun s => M.isSchwartz_along_trace k s t]
    simp [fibrewiseCupProduct, z, integ_zero (dist₂ κ _).empty]) (M.kills n (insert n S)) (fun a m => mem_lev.2 fun l h => mem_lev.1 m l (.inr h))
    fun a m => ⟨_, kill_spec n m⟩
  let φ (v : TVx K J J₂) : AffPar K e lo × LVx K J₂ := (ofPar (ret _ v.2.1), v.2.2)
  have mor : AffineCocycles.Mor (triSite P χ e lo) (M.amb.site (lev K e lo ∅).subtype) (fun v => (⟨(φ v).1, mem_lev_empty _⟩, v.2.2)) id := by
    refine ⟨.id, subset_rfl, fun _ => trivial, ?_, ?_⟩
    · rintro s - ne _ ⟨z, m : z.1 ∈ stable P _, rfl⟩
      simp only [List.map_map] at m
      exact sum_mem_stable P ne _ m (M.mem _)
    · rintro _ ⟨γ, γ₂, t, rfl⟩
      obtain ⟨γ, rfl, rfl⟩ := t.exists
      exact ⟨_, ⟨⟨ofPar γ, mem_lev_empty _⟩, rfl⟩, (M.χ_eq (ofPar γ)).symm, fun z => by simp [amb], fun v => by simp [φ, ret_mul, smul_eq]⟩
  let ψ (v : TVx K J J₂ × Bool) : Vx K J := ((bif v.2 then v.1.1 else (vJ (φ v.1)).1.1, infl e lo v.1.2.2.2), 0)
  have al (u v) : (ψ u).2 ∈ Kron.along (ψ v).1.2 := AffineCocycles.along_zero
  refine exact_comb (exact_pull mor (step _ _ (step _ _ ex))) (exact_prism (c := fun s => κ.c J (s.map ψ))
    (fun s => (κ.cocycle J).dist _ (allowed_map al s)) (fun s _ => closed_map κ al s) (fun s r U _ le t j => ?_) ?_) 1 1 fun s U _ _ => ?_
  · exact zero_map al (κ.cocycle J).1 r t (j.mono_right (stable_mono P (List.forall_mem_map.2 fun v m => List.mem_map.2 ⟨_, le v m, rfl⟩)))
  · rintro _ ⟨γ, γ₂, t, rfl⟩ - r U - - hU
    obtain ⟨γ, rfl, rfl⟩ := t.exists
    refine .trans (by simp only [pt_zero, zero_add]) (sym_map al (κ.cocycle J).1 (t := 0) (γ := γ.1)
      (f := Prod.map (fun v => (γ * v.1, γ * v.2.1, actVx (mid γ) v.2.2)) id) ?_ r hU)
    rintro ⟨v, _ | _⟩ <;> simp [ψ, φ, vJ, mv, actVx, map_infl, ret_mul, mul_assoc]
  · simp only [AffineCocycles.pull, fibrewiseCupProduct, c₂, List.length_map, ← List.map_take, ← List.map_drop, List.map_map, one_mul, neg_mul, ← sub_eq_add_neg, defect, Ch.cup]
    unfold along alongFib trace
    simp only [List.map_map]
    rw [show ψ ∘ (·, false) = vJ ∘ φ from funext fun v => Prod.ext rfl (AffineCocycles.sumRat_zero e).symm]
    exact (sub_add_sub_cancel' ..).symm

end Model
end ArtinAllFields.Bd.Loc
