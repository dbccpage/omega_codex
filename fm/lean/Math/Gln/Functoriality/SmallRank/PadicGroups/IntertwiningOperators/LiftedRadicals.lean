import Gln.Functoriality.SmallRank.PadicGroups.IntertwiningOperators.AdjacentChambers
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open scoped Pointwise NNReal
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace SymplecticTransfer.G4
open AdelicSymplecticBasics G1
variable {F : Type} [Field F] [NumberField F] {n : ℕ} {v : Pl F}
variable {ψ : AddChar (Fv F v) Circle} {M : Mp n v ψ} {𝔣 : Fam n v} {l l' : 𝔣.Ch} {lam : Fin n → ℤ}
variable (M) in
def LiftedRadical (lam : Fin n → ℤ) : Subgroup M.G where
  carrier := {x | M.pr x ∈ localUnipotentRadicalSp v lam ∧ Can M x}
  one_mem' := ⟨by simp, 1, by simp, by simp⟩
  mul_mem' a b := ⟨by simpa using mul_mem a.1 b.1, can_mul_u M a.2 b.2 a.1 b.1⟩
  inv_mem' := fun {x} ⟨a, y, hy, e⟩ => ⟨by simpa using a, y⁻¹, nil_inv hy
    (by rw [← Submonoid.coe_mul, ← map_mul]; simp) (by rw [← Submonoid.coe_mul, ← map_mul]; simp), by simp [e]⟩
variable (M) in
abbrev PP (lam : Fin n → ℤ) : Subgroup M.G := (parabolicSp v lam).comap M.pr
theorem pr_can_eq_of_mem_uSp {u} (h : u ∈ localUnipotentRadicalSp v lam) : M.pr (can M u) = u := (can_spec M (u_nil h)).1
theorem canonicalLift_mem_liftedRadical {u} (h : u ∈ localUnipotentRadicalSp v lam) : can M u ∈ LiftedRadical M lam :=
  ⟨by rwa [pr_can_eq_of_mem_uSp h], (can_spec M (u_nil h)).2⟩
theorem liftedRadical_le_liftedParabolic : LiftedRadical M lam ≤ PP M lam := fun _ h => uSp_le _ h.1
theorem conj_mem_VV_of_mem_PP {p x} (hp : p ∈ PP M lam) (h : x ∈ LiftedRadical M lam) : p * x * p⁻¹ ∈ LiftedRadical M lam :=
  ⟨by simpa using u_conj hp h.1, can_conj M p h.2⟩
theorem canonicalLift_conj {u} (h : u ∈ localUnipotentRadicalSp v lam) (y : M.G) : can M (M.pr y * u * (M.pr y)⁻¹) = y * can M u * y⁻¹ := by
  rw [← can_eq M (can_conj M y (canonicalLift_mem_liftedRadical h).2)]; simp [pr_can_eq_of_mem_uSp h]
variable (M) in
def mp (lam : Fin n → ℤ) (x : M.G) : M.G := x * (can M ((pj lam (M.pr x))⁻¹ * M.pr x))⁻¹
theorem proj_liftedLeviProjection {x} (h : x ∈ PP M lam) : M.pr (mp M lam x) = pj lam (M.pr x) := by
  simp [mp, pr_can_eq_of_mem_uSp (pj_inv_mul_mem_uSp h)]
theorem mp_dec {x} (h : x ∈ PP M lam) : ∃ u ∈ LiftedRadical M lam, x = mp M lam x * u :=
  ⟨_, canonicalLift_mem_liftedRadical (pj_inv_mul_mem_uSp h), by simp [mp]⟩
theorem mp_eq {m u} (hm : M.pr m ∈ leviSp v lam) (hu : u ∈ LiftedRadical M lam) : mp M lam (m * u) = m := by
  rw [mp, map_mul, leviProjection_mul (leviSp_le _ hm) (uSp_le _ hu.1), pj_eq_self_of_mem_leviSp hm, pj_eq_one_of_mem_uSp hu.1]
  simp [can_eq M hu.2]
theorem mp_lev {m} (hm : M.pr m ∈ leviSp v lam) : mp M lam m = m := by simpa using mp_eq hm (one_mem _)
theorem mp_mul {x y} (hx : x ∈ PP M lam) (hy : y ∈ PP M lam) :
    mp M lam (x * y) = mp M lam x * mp M lam y := by
  obtain ⟨u, hu, e⟩ := mp_dec hx
  obtain ⟨u', hu', e'⟩ := mp_dec hy
  have a : M.pr (mp M lam x) ∈ leviSp v lam := proj_liftedLeviProjection hx ▸ leviProjection_mem_leviSp hx
  have b : M.pr (mp M lam y) ∈ leviSp v lam := proj_liftedLeviProjection hy ▸ leviProjection_mem_leviSp hy
  generalize mp M lam x = m at *
  generalize mp M lam y = m' at *
  have : x * y = m * m' * (m'⁻¹ * u * m'⁻¹⁻¹ * u') := by rw [e, e']; group
  rw [this, mp_eq (by simpa using mul_mem a b) (mul_mem (conj_mem_VV_of_mem_PP (inv_mem (leviSp_le _ b)) hu) hu')]
variable (M) in
def gam (lam : Fin n → ℤ) (x : M.G) : ℂ := Classical.epsilon fun c => IsGam M (mp M lam x) c
theorem gam_eq {x c} (h : IsGam M (mp M lam x) c) : gam M lam x = c :=
  gam_unique M (Classical.epsilon_spec ⟨c, h⟩) h
theorem gam_spec (hl : 𝔣.Reg l) {x} (h : x ∈ PP M (𝔣.up l)) : IsGam M (mp M (𝔣.up l) x) (gam M (𝔣.up l) x) :=
  Classical.epsilon_spec (exists_gam M ((proj_liftedLeviProjection h).trans (lev_eq hl (leviProjection_mem_leviSp h))))
theorem isGam_central_mul {x c} (h : IsGam M x c) : IsGam M (M.zz * x) (-c) := by
  obtain ⟨a, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨a, .inr ⟨rfl, rfl⟩⟩
  · exact ⟨a, .inl ⟨by rw [← mul_assoc, M.central_mul_self, one_mul], neg_neg _⟩⟩
theorem gam_one : IsGam M 1 1 := gam_can M (one_mem (LiftedRadical M 0)).2 (a := 1) (by simp)
theorem comm_lift {x y a b} (ha : M.pr x = mS a) (hb : M.pr y = mS b) (h : M.pr x * M.pr y = M.pr y * M.pr x) :
    x * y = y * x := by
  obtain ⟨c, hc⟩ := exists_gam M ha
  obtain ⟨c', hc'⟩ := exists_gam M hb
  refine (M.eq_or_eq_central_mul_of_proj_eq (by simpa using h)).resolve_right fun e => ?_
  have := gam_unique M (gam_mul M hc hc') (e ▸ isGam_central_mul (gam_mul M hc' hc))
  have h2 : c * c' = 0 := by linear_combination this / 2
  have := congrArg norm h2
  simp [gam_norm M hc, gam_norm M hc'] at this
variable (M 𝔣) in
def E (l : 𝔣.Ch) (z : 𝔣.Z) (x : M.G) : Module.End ℂ 𝔣.Y :=
  (gam M (𝔣.up l) x * ch 𝔣 (z + 𝔣.rhoL l) (M.pr x)) • dl 𝔣 (bl 𝔣 (M.pr x))
theorem E_mul (hl : 𝔣.Reg l) (z) {x y} (hx : x ∈ PP M (𝔣.up l)) (hy : y ∈ PP M (𝔣.up l)) :
    E M 𝔣 l z (x * y) = E M 𝔣 l z x * E M 𝔣 l z y := by
  have : gam M (𝔣.up l) (x * y) = gam M (𝔣.up l) x * gam M (𝔣.up l) y :=
    gam_eq (mp_mul hx hy ▸ gam_mul M (gam_spec hl hx) (gam_spec hl hy))
  simp only [E, this, map_mul, (isCh_ch_of_reg hl _).1 _ hx _ hy, leviBlock_mul hl hx hy, smul_mul_smul_comm]
  congr 1; ring
theorem E_u (hl : 𝔣.Reg l) (z) {u} (h : u ∈ LiftedRadical M (𝔣.up l)) : E M 𝔣 l z u = 1 := by
  have : gam M (𝔣.up l) u = 1 := gam_eq (by
    have := mp_eq (m := 1) (by simp) h
    rw [one_mul] at this; rw [this]; exact gam_one)
  simp [E, this, (isCh_ch_of_reg hl _).u (uSp_le _ h.1) h.1, leviBlock_eq_one_of_mem_radical hl h.1]
theorem inducingRep_central (hl : 𝔣.Reg l) (z) : E M 𝔣 l z M.zz = -1 := by
  have : gam M (𝔣.up l) M.zz = -1 := gam_eq (by
    rw [mp_lev (by simp [M.metaplectic_pr_zz_eq_one])]; simpa using isGam_central_mul (gam_one (M := M)))
  simp [E, this, M.metaplectic_pr_zz_eq_one, (isCh_ch_of_reg hl _).2 1 (one_mem _) (one_mem _), leviBlock_eq_one_of_mem_radical hl (one_mem _)]
  exact LinearMap.ext fun y => by simp
theorem inducingRep_leviLift (hl : 𝔣.Reg l) (z) {b p} (h : 𝔣.β.HasLeviComponent b p) (h' : ∀ i j, 𝔣.β.blk i ≠ 𝔣.β.blk j → p.val i j = 0) :
    E M 𝔣 l z (M.mt p) = (M.γψ p.val.det * ∏ i, (‖(b i).val.det‖ : ℂ) ^ (z i + 𝔣.rhoL l i)) •
      PiTensorProduct.map (fun i => (𝔣.δ i).π (b i)) := by
  have : gam M (𝔣.up l) (M.mt p) = M.γψ p.val.det := gam_eq (by
    rw [mp_lev (M.proj_auxMap_eq p ▸ mS_mem_leviSp_of_blockDiagonal h' l)]; exact isGam_leviLift_weilIndex_det M p)
  simp only [E, this, M.proj_auxMap_eq, ch_eq_prod_norm_det_bl_cpow hl (leviSp_le _ (mS_mem_leviSp_of_blockDiagonal h' l)), bl_mS_eq_of_inQ h]; rfl
variable (M) in
def CoverInducingRepresentation (hl : 𝔣.Reg l) (z : 𝔣.Z) : Representation ℂ (PP M (𝔣.up l)) 𝔣.Y where
  toFun x := E M 𝔣 l z x.1
  map_one' := E_u hl z (one_mem _)
  map_mul' x y := E_mul hl z x.2 y.2
theorem gluedSection_iff (hl : 𝔣.Reg l) {z f} : IsGenuineInducedSection M 𝔣 l z f ↔ IsOpen {k : M.K' | ∀ x, f (x * M.s k) = f x} ∧
    ∀ p ∈ PP M (𝔣.up l), ∀ g, f (p * g) = E M 𝔣 l z p (f g) := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨h4, fun p hp g => ?_⟩
    obtain ⟨u, hu, e⟩ := mp_dec hp
    have a := (proj_liftedLeviProjection hp).trans (lev_eq hl (leviProjection_mem_leviSp hp))
    have a' : mp M (𝔣.up l) p ∈ PP M (𝔣.up l) := by
      rw [Subgroup.mem_comap, proj_liftedLeviProjection hp]; exact pj_mem_parabolicSp hp
    generalize mp M (𝔣.up l) p = m at *
    generalize bl 𝔣 (pj (𝔣.up l) (M.pr p)) = b at *
    have q := 𝔣.β.hasLeviComponent_levi b
    have hu' : f (u * g) = f g := by rw [← can_eq M hu.2]; exact h3 _ hu.1 g
    rw [e, E_mul hl z a' (liftedRadical_le_liftedParabolic hu), E_u hl z hu, mul_one, mul_assoc, ← hu']
    rcases M.eq_or_eq_central_mul_of_proj_eq (a.trans (M.proj_auxMap_eq _).symm) with c | c
    · rw [c, h2 b _ _ q (levi_off b), inducingRep_leviLift hl z q (levi_off b)]; rfl
    · rw [c, mul_assoc, h1, h2 b _ _ q (levi_off b), E_mul hl z (by simp [M.metaplectic_pr_zz_eq_one])
        (by simpa [M.proj_auxMap_eq] using leviSp_le _ (mS_mem_leviSp_of_blockDiagonal (levi_off b) l)), inducingRep_central hl, inducingRep_leviLift hl z q (levi_off b)]
      simp
  · rintro ⟨h1, h2⟩
    refine ⟨fun x => ?_, fun b p x q o => ?_, fun u hu x => ?_, h1⟩
    · rw [h2 _ (by simp [M.metaplectic_pr_zz_eq_one]), inducingRep_central hl]; simp
    · rw [h2 _ (by simpa [M.proj_auxMap_eq] using leviSp_le _ (mS_mem_leviSp_of_blockDiagonal o l)), inducingRep_leviLift hl z q o]; rfl
    · rw [h2 _ (liftedRadical_le_liftedParabolic (canonicalLift_mem_liftedRadical hu)), E_u hl z (canonicalLift_mem_liftedRadical hu)]; rfl
theorem E_add (hl : 𝔣.Reg l) (z d) {p} (hp : p ∈ PP M (𝔣.up l)) :
    E M 𝔣 l (z + d) p = ch 𝔣 d (M.pr p) • E M 𝔣 l z p := by
  simp only [E, add_right_comm z d, blockCharacter_add hl hp (z + _) d, smul_smul]; congr 1; ring
theorem gluedSection_tw (hl : 𝔣.Reg l) {z f} (h : IsGenuineInducedSection M 𝔣 l z f) (d) :
    IsGenuineInducedSection M 𝔣 l (z + d) fun x => ht 𝔣 l d (M.pr x) • f x := by
  rw [gluedSection_iff hl] at h ⊢
  refine ⟨LA.open_of_nhds M (fun x => ht 𝔣 l d (M.pr x) • f x) ?_, fun p hp g => ?_⟩
  · filter_upwards [LA.ev_f M h.1, LA.ev_K M (isOpen_Kv.mem_nhds (one_mem _))] with k a b x
    rw [a, map_mul, M.projSection, ht_K hl _ _ b]
  · rw [h.2 p hp, E_add hl z d hp, map_mul, ht_P hl _ hp]; simp [smul_smul, mul_comm]
theorem iwasawa_decomposition_cover (lam) (x : M.G) : ∃ p ∈ PP M lam, ∃ k, M.pr k ∈ Kv n v ∧ x = p * k := by
  obtain ⟨p, hp, k, hk, e⟩ := iwasawa_decomposition_parabolicSp₂ lam (M.pr x)
  exact ⟨x * (M.lift k)⁻¹, by simpa [M.proj_lift₂, e] using hp, M.lift k, by simpa [M.proj_lift₂], by simp⟩
theorem gluedSection_ext (hl : 𝔣.Reg l) {z f g} (h : IsGenuineInducedSection M 𝔣 l z f) (h' : IsGenuineInducedSection M 𝔣 l z g)
    (e : ∀ x, M.pr x ∈ Kv n v → f x = g x) : f = g := funext fun x => by
  obtain ⟨p, hp, k, hk, rfl⟩ := iwasawa_decomposition_cover (𝔣.up l) x
  rw [((gluedSection_iff hl).1 h).2 p hp, ((gluedSection_iff hl).1 h').2 p hp, e k hk]
theorem flat_tw (hl : 𝔣.Reg l) {z₀ f} (h : IsGenuineInducedSection M 𝔣 l z₀ f) :
    IsFlatGenuineSection M 𝔣 l fun z x => ht 𝔣 l (z - z₀) (M.pr x) • f x :=
  ⟨fun z => by simpa using gluedSection_tw hl h (z - z₀), fun z z' x hx => by simp only [ht_one hl _ hx]⟩
theorem flat_eq (hl : 𝔣.Reg l) {f} (h : IsFlatGenuineSection M 𝔣 l f) (z z₀ x) :
    f z x = ht 𝔣 l (z - z₀) (M.pr x) • f z₀ x :=
  congrFun (gluedSection_ext hl (h.1 z) ((flat_tw hl (h.1 z₀)).1 z) fun x hx => by
    simp [ht_one hl _ hx, h.2 z z₀ x hx]) x
theorem gSec_rt_of_gSec (hl : 𝔣.Reg l) {z f} (h : IsGenuineInducedSection M 𝔣 l z f) (x) : IsGenuineInducedSection M 𝔣 l z (rt x f) := by
  rw [gluedSection_iff hl] at h ⊢
  exact ⟨LA.isOpen_stabilizer_rightTranslate M h.1 x, fun p hp g => by simp only [rt, mul_assoc, h.2 p hp]⟩
end SymplecticTransfer.G4
