import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.GlobalDefs
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.TwistWeights
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.BoundaryRingTheorems
import Gln.ArtinConjecture.SolubleLayers.LinearMethod.Crystalline.PositionCondition.EnoughLines
import Gln.ArtinConjecture.SolubleLayers.SelmerGroups.Kurihara.GaloisNumbers

noncomputable section
open Function

namespace ArtinSoluble.L.Crys.PositionCondition
open Matrix Tate Lines

section
variable {Λ R G ν m N : Type} [CommRing Λ] [CommRing R] [Group G] [TopologicalSpace G] [Fintype ν] [DecidableEq ν] [Fintype N]
  (ρ : MatRep G ν Λ) (ψ : Λ →+* R) (J : Set G)

def universalCocycles : Submodule R (G → ν → R) := letI := ψ.toAlgebra; contCocycles Λ (ρ.map ψ).lin J

def param (u : G → Matrix ν N Λ) : (N → R) →ₗ[R] G → ν → R := .pi fun g => ((u g).map ψ).mulVecLin

theorem block_apply {a b : ν → Type} [∀ v, Fintype (b v)] (M : ∀ v, Matrix (a v) (b v) Λ) (x v i) :
    ((blockDiagonal' M).map ψ *ᵥ x) ⟨v, i⟩ = ((M v).map ψ *ᵥ (x ⟨v, ·⟩)) i := by
  rw [mulVec, dotProduct, Fintype.sum_sigma, Fintype.sum_eq_single v fun w n => by simp [blockDiagonal'_apply_ne _ _ _ n.symm]]; simp; rfl

theorem mem_universalCocycles_iff {h} : h ∈ universalCocycles ρ ψ J ↔ (∀ a b, h (a * b) = h a + ρ.map ψ a *ᵥ h b) ∧ (letI := ψ.toAlgebra; IsCont Λ h) ∧ ∀ g ∈ J, h g = 0 :=
  letI := ψ.toAlgebra; ⟨fun h => ⟨h.1, h.2, h.3⟩, fun h => ⟨h.1, h.2.1, h.2.2⟩⟩

variable {ρ J}

theorem bijOn_param {D : Matrix m N Λ} {u} (P : Presents (ρ.cocycleFam Λ J) D u) (b) :
    Set.BijOn (param ψ u) {x | (fromRows D (u b)).map ψ *ᵥ x = 0} {h | h ∈ universalCocycles ρ ψ J ∧ h b = 0} := by
  have : Set.BijOn (param ψ u) {x | D.map ψ *ᵥ x = 0} (universalCocycles ρ ψ J) := by
    let _ := ψ.toAlgebra
    exact ⟨fun x d => let k := (P R).1 d; ⟨k.1, k.2, k.3⟩, (P R).2.1, fun h k => (P R).2.2 ⟨k.1, k.2, k.3⟩⟩
  simp only [fromRows_map, fromRows_mulVec, ← Sum.elim_zero_zero, Sum.elim_eq_iff]
  exact ⟨fun x h => ⟨this.1 h.1, h.2⟩, this.2.1.mono fun _ h => h.1, fun h k => by obtain ⟨x, d, rfl⟩ := this.2.2 k.1; exact ⟨x, ⟨d, k.2⟩, rfl⟩⟩

theorem comp_mem_cocycles_pullback {G' : Type} [Group G'] [TopologicalSpace G'] (f : G' →ₜ* G) {ρ' : MatRep G' ν Λ} (e : ∀ g, ρ' g = ρ (f g)) {h}
    (k : h ∈ universalCocycles ρ ψ J) : (fun g => h (f g)) ∈ universalCocycles ρ' ψ ∅ :=
  letI := ψ.toAlgebra; ⟨fun a b => by simpa [e] using k.mul (f a) (f b), k.cont.comp f.continuous, nofun⟩
end

variable {p : ℕ} [Fact p.Prime] {C A ν n : Type} [NormedField C] [NormedAlgebra ℚ_[p] C] [NormedAlgebra (PadicAlgCl p) C]
  [IsUltrametricDist C] [CompleteSpace C] [IsAlgClosed C] [NormedCommRing A] [NormedAlgebra C A] [IsJet C A]
  [Fintype ν] [DecidableEq ν] [Fintype n] [DecidableEq n] {S : Site p C A ν}
  [NormedAlgebra (PadicAlgCl p) A] [IsScalarTower (PadicAlgCl p) C A] [NormOneClass A] [IsUltrametricDist A] [CompleteSpace A]
  (X : Geo S) {R : Type} [CommRing R] {χ : S.X}

abbrev Λ' := Iwasawa X.Λ S.G
instance : CA.IsCNL (Λ' X) := {}
abbrev evA (χ : S.X) : Λ' X →+* A := X.point.evHom (p := p) χ
def evC (χ : S.X) : Λ' X →+* C := (IsJet.r (C := C) (A := A)).toRingHom.comp (evA X χ)

variable (S) in
abbrev Ω : Type := Σ b : S.β, S.H b.1

variable (ψ : Λ' X →+* R)

theorem univ_eq (g) : X.univ.map ψ g = ψ (.of _ (X.tor g)) • X.ρ.map (ψ.comp (algebraMap _ _)) g := Matrix.ext fun _ _ => ψ.map_mul _ _
theorem evA_comp (χ) : (evA X χ).comp (algebraMap _ _) = X.ι := RingHom.ext fun a => ev_algebraMap (p := p) _ a χ
theorem evC_comp (χ) : (evC X χ).comp (algebraMap _ _) = X.ι₀ := congrArg (IsJet.r (C := C) (A := A)).toRingHom.comp (evA_comp X χ)
theorem evC_of (g) : evC X χ (.of _ g) = χ g := by simp [evC, ev_of (p := p)]
theorem univ_A (χ g) : X.univ.map (evA X χ) g = X.tw X.ι χ g := by rw [univ_eq, evA_comp]; simp [ev_of (p := p), Geo.tw]
theorem univ_C (χ g) : X.univ.map (evC X χ) g = X.tw X.ι₀ χ g := by rw [univ_eq, evC_comp, evC_of]; rfl

theorem tw_dec (u g) : X.tw X.ι₀ χ (X.dec u g) = diagonal fun j => χ (S.π u g) * S.ψ₀ (u, j) g := by
  ext; simp [Geo.tw, Geo.ι₀, X.ρ_dec, X.tor_dec, diagonal]

theorem univ_rep : X.univ.IsRep (Λ' X) X.T := by
  refine ((X.rep.mono X.sub).localHom (algebraMap X.Λ (Λ' X))).twist
    (IsCont.comp (h := fun g => (Iwasawa.univChar X.Λ S.G g : Λ' X)) (isCont_char_iff.2 fun n => ?_) X.tor.continuous) fun g h => by simp [X.tor_unr g h]
  obtain ⟨U, hU⟩ := Iwasawa.adicCont_univChar S.G (IsLocalRing.maximalIdeal X.Λ) X.rep.p_mem n
  rw [Iwasawa.maximalIdeal_eq]
  exact Filter.mem_of_superset U.mem_nhds_one hU

abbrev Coc (Q : n → Marked p) := universalCocycles X.univ ψ (inertiaOff X.K.toSubgroup (X.T ∪ primes X.K Q))
abbrev bd := cobd (X.univ.map ψ).lin

theorem bd_mem {T} (h : X.T ⊆ T) (t) : bd X ψ t ∈ universalCocycles X.univ ψ (inertiaOff X.K.toSubgroup T) :=
  letI := ψ.toAlgebra; (((univ_rep X).mono h).base R).cobd t

def part (u) : (Ω S → R) →ₗ[R] S.H u → ν → R := ⟨⟨fun y g j => y ⟨(u, j), g⟩, fun _ _ => rfl⟩, fun _ _ => rfl⟩
def whole (x : ∀ u, S.H u → ν → R) (ω : Ω S) : R := x ω.1.1 ω.2 ω.1.2

@[simp] theorem part_whole (x : ∀ u, S.H u → ν → R) (u) : part u (whole x) = x u := rfl
theorem part_ext {y z : Ω S → R} (h : ∀ u g, part u y g = part u z g) : y = z := funext fun ω => congrFun (h _ ω.2) _

def LocalCohomologyAboveP : Submodule R (Ω S → R) := ⨅ u, (universalCocycles (X.univ.pull (X.dec u).toMonoidHom) ψ ∅ ⊓ LinearMap.ker (.proj (S.base u))).comap (part u)

theorem mem_Lc {y} : y ∈ LocalCohomologyAboveP X ψ ↔ ∀ u, part u y ∈ universalCocycles (X.univ.pull (X.dec u).toMonoidHom) ψ ∅ ∧ part u y (S.base u) = 0 := Submodule.mem_iInf _

theorem exists_equiv_toK_eq_dec (u) : ∃ e : S.H u ≃ₜ* Loc X.K.toSubgroup (X.place u), ∀ g, toK (e g) = X.dec u g := by
  have : CompactSpace (S.H u) := isCompact_iff_compactSpace.1 (S.K u).fixingSubgroup_isClosed.isCompact
  let e : S.H u ≃ Loc X.K.toSubgroup (X.place u) := .ofBijective (fun g => ⟨X.dec u g, (X.dec_range u _).2 ⟨g, rfl⟩, (X.dec u g).2⟩)
    ⟨fun a b h => X.dec_injective u (Subtype.ext (Subtype.mk.inj h)), fun g => let ⟨s, h⟩ := (X.dec_range u (toK g)).1 g.2.1; ⟨s, Subtype.ext (congrArg Subtype.val h :)⟩⟩
  have c : Continuous e := (X.dec u).continuous.subtype_val.subtype_mk _
  exact ⟨⟨⟨e, fun a b => Subtype.ext congr($(map_mul (X.dec u) a b).1)⟩, c, c.continuous_symm_of_equiv_compact_to_t2⟩, fun _ => rfl⟩

def de (u) := (exists_equiv_toK_eq_dec X u).choose
theorem toK_decompositionElement (u g) : toK (de X u g) = X.dec u g := (exists_equiv_toK_eq_dec X u).choose_spec g

theorem comp_de_mem_universalCocycles_iff (u h) : (fun g => h (de X u g)) ∈ universalCocycles (X.univ.pull (X.dec u).toMonoidHom) ψ ∅ ↔ h ∈ universalCocycles (X.univ.loc (X.place u)) ψ ∅ :=
  ⟨fun k => by simpa using comp_mem_cocycles_pullback (ρ := X.univ.pull (X.dec u).toMonoidHom) (ρ' := X.univ.loc (X.place u)) ψ (.toContinuousMonoidHom (de X u).symm) (k := k) fun g => congrArg X.univ (show toK g = _ by simp [← toK_decompositionElement]),
    comp_mem_cocycles_pullback (ρ := X.univ.loc (X.place u)) ψ (.toContinuousMonoidHom (de X u)) fun g => congrArg X.univ (toK_decompositionElement X u g).symm⟩

theorem exists_ext (φ : Λ' X →+* C) (e : n → Ω S) (inj : ∀ y ∈ LocalCohomologyAboveP X φ, y ∘ e = 0 → y = 0) : ∃ (f : _) (M : Matrix (Ω S) n (Λ' X)), φ f ≠ 0 ∧
    ∀ {R : Type} [CommRing R] (ψ : _ →+* R), ∀ y ∈ LocalCohomologyAboveP X ψ, M.map ψ *ᵥ y ∘ e = ψ f • y := by
  choose m N D u _ P _ using fun u => (univ_rep X).exists_presents_local (X.place u)
  have B := fun {R : Type} [CommRing R] (ψ : _ →+* R) v => bijOn_param ψ (P v) (de X v (S.base v))
  obtain ⟨U, hU⟩ : ∃ U : Matrix (Ω S) (Σ v, Fin (N v)) (Λ' X), ∀ {R : Type} [CommRing R] (ψ : _ →+* R) x,
      U.map ψ *ᵥ x = whole fun v g => param ψ (u v) (x ⟨v, ·⟩) (de X v g) :=
    ⟨of fun ω => blockDiagonal' (fun v => of fun a : S.H v × ν => u v (de X v a.1) a.2) ⟨ω.1.1, ω.2, ω.1.2⟩, fun ψ x => funext fun ω =>
      block_apply ψ (fun v => of fun a : S.H v × ν => u v (de X v a.1) a.2) x ω.1.1 (ω.2, ω.1.2)⟩
  let D' := fun v => fromRows (D v) (u v (de X v (S.base v)))
  obtain ⟨f, M, f0, hM⟩ := exists_solve φ (blockDiagonal' D') (U.submatrix e id) fun x d z => by
    have d : ∀ v, (D' v).map φ *ᵥ (x ⟨v, ·⟩) = 0 := fun v => funext fun i => by rw [← block_apply φ D' x, d]; rfl
    have := inj (U.map φ *ᵥ x) (hU φ x ▸ (mem_Lc X φ).2 fun v => ((B φ v).1 (d v)).imp_left (comp_de_mem_universalCocycles_iff X φ v _).2) z
    rw [hU] at this
    exact funext fun ⟨v, i⟩ => congrFun ((B φ v).2.1 (d v) (mulVec_zero _)
      (by rw [map_zero]; funext g; obtain ⟨g, rfl⟩ := (de X v).surjective g; exact (congrArg (part v · g) this :))) i
  refine ⟨f, U * M, f0, fun ψ y hy => ?_⟩
  choose x d hx using fun v => (B ψ v).surjOn (a := fun g => part v y ((de X v).symm g))
    ⟨(comp_de_mem_universalCocycles_iff X ψ v _).1 (by simpa using ((mem_Lc X ψ).1 hy v).1), by simpa using ((mem_Lc X ψ).1 hy v).2⟩
  obtain rfl : U.map ψ *ᵥ (fun i => x i.1 i.2) = y := part_ext (by simp [hU, hx])
  rw [← mulVec_smul, ← hM ψ (fun i => x i.1 i.2) (funext fun ⟨v, i⟩ => (block_apply ψ D' (fun i => x i.1 i.2) v i).trans (congrFun (d v) i)), Matrix.map_mul, ← mulVec_mulVec]; rfl

def Cls (x : ∀ u, S.H u → ν → R) (y : Ω S → R) : Prop := ∀ u, ∃ t, ∀ g, x u g = part u y g + bd X ψ t (X.dec u g)

def den : Λ' X := ∏ u, (X.univ (X.dec u (S.base u)) - 1).det

theorem den_eq : ψ (den X) = ∏ u, (X.univ.map ψ (X.dec u (S.base u)) - 1).det := by simp only [den, map_prod, ψ.map_det, map_sub, map_one]; rfl

theorem den_ne (h : χ ∈ S.clean) : evC X χ (den X) ≠ 0 := by
  simp only [den_eq, univ_C, tw_dec, ← diagonal_one, diagonal_sub, det_diagonal, Finset.prod_ne_zero_iff, sub_ne_zero]
  exact fun u _ j _ e => S.base_ne χ h (u, j) (e ▸ .one)

theorem exists_adj (u) : ∃ N, (X.univ (X.dec u (S.base u)) - 1) * N = diagonal (fun _ => den X) ∧ N * (X.univ (X.dec u (S.base u)) - 1) = diagonal fun _ => den X := by
  obtain ⟨c, e⟩ : (X.univ (X.dec u (S.base u)) - 1).det ∣ den X := Finset.dvd_prod_of_mem _ (Finset.mem_univ u)
  exact ⟨c • adjugate (X.univ (X.dec u (S.base u)) - 1), by simp [mul_adjugate, adjugate_mul, ← smul_one_eq_diagonal, e, smul_smul, mul_comm c]⟩

def adj (u) := (exists_adj X u).choose

theorem adj_spec (u t) : bd X ψ ((adj X u).map ψ *ᵥ t) (X.dec u (S.base u)) = ψ (den X) • t ∧
    (adj X u).map ψ *ᵥ bd X ψ t (X.dec u (S.base u)) = ψ (den X) • t := by
  refine (exists_adj X u).choose_spec.imp (fun h => ?_) fun h => ?_ <;>
  · have := congrArg (ψ.mapMatrix · *ᵥ t) h
    simp only [map_mul, map_sub, map_one, ← mulVec_mulVec, sub_mulVec, one_mulVec] at this
    exact this.trans (by simp)

def scaledNormalisedCochain : (∀ u, S.H u → ν → R) →ₗ[R] Ω S → R where
  toFun x := whole fun u g => ψ (den X) • x u g - bd X ψ ((adj X u).map ψ *ᵥ x u (S.base u)) (X.dec u g)
  map_add' _ _ := part_ext fun _ _ => by simp only [map_add, part_whole, Pi.add_apply, mulVec_add]; module
  map_smul' _ _ := part_ext fun _ _ => by simp only [_root_.map_smul, part_whole, Pi.smul_apply, mulVec_smul, RingHom.id_apply]; module

theorem part_nor_eq_sub_bd (x u g) : part u (scaledNormalisedCochain X ψ x) g = ψ (den X) • x u g - bd X ψ ((adj X u).map ψ *ᵥ x u (S.base u)) (X.dec u g) := rfl

theorem nor_mem_localCohomologyAboveP {x : ∀ u, S.H u → ν → R} (h : ∀ u, x u ∈ universalCocycles (X.univ.pull (X.dec u).toMonoidHom) ψ ∅) : scaledNormalisedCochain X ψ x ∈ LocalCohomologyAboveP X ψ :=
  (mem_Lc X ψ).2 fun u => ⟨(Submodule.sub_mem _ (Submodule.smul_mem _ (ψ (den X)) (h u))
    (comp_mem_cocycles_pullback (ρ := X.univ) ψ (X.dec u) (fun _ => rfl) (bd_mem X ψ le_rfl ((adj X u).map ψ *ᵥ x u (S.base u)))) :),
    sub_eq_zero.2 (adj_spec X ψ u _).1.symm⟩

theorem cls_iff (un : IsUnit (ψ (den X))) {x y} (hy : y ∈ LocalCohomologyAboveP X ψ) : Cls X ψ x y ↔ scaledNormalisedCochain X ψ x = ψ (den X) • y := by
  refine ⟨fun h => part_ext fun u g => ?_, fun h u => ⟨un.unit⁻¹.1 • (adj X u).map ψ *ᵥ x u (S.base u), fun g => un.smul_left_cancel.1 ?_⟩⟩
  · obtain ⟨t, e⟩ := h u
    rw [part_nor_eq_sub_bd, e, e, ((mem_Lc X ψ).1 hy u).2, zero_add, (adj_spec X ψ u _).2]; simp [-cobd_apply]
  · rw [_root_.map_smul, smul_add, Pi.smul_apply, smul_smul, un.mul_val_inv, one_smul, ← sub_eq_iff_eq_add, ← part_nor_eq_sub_bd, h]; rfl

def decs : (X.K.toSubgroup → ν → R) →ₗ[R] ∀ u, S.H u → ν → R := ⟨⟨fun h u g => h (X.dec u g), fun _ _ => rfl⟩, fun _ _ => rfl⟩

abbrev rws (Q : n → Marked p) := X.rows (ψ.comp (algebraMap X.Λ _)) Q

def co (Q : n → Marked p) (J : Finset n) := LinearMap.funLeft R R (Charts.sel J) ∘ₗ sf X.K.toSubgroup Q (rws X ψ Q)

theorem line (un : IsUnit (p : R)) {γ} (h : γ ∈ X.pivots) : IsLineMat 1 (X.univ.map ψ γ) (ψ.comp (algebraMap X.Λ _) ∘ X.ℓ (X.ρ γ)) 0 0 := by
  rw [univ_eq, (X.pivot_triv γ h).1, map_one, map_one, one_smul]; exact X.line γ h R _ un

theorem co_bd (un : IsUnit (p : R)) {Q : n → _} (hQ : X.AreLines Q) (J t) : co X ψ Q J (bd X ψ t) = 0 := by
  suffices ∀ i, sf X.K.toSubgroup Q (rws X ψ Q) (bd X ψ t) i = 0 from funext fun _ => this _
  rintro (i | i)
  · simp [(univ_rep X).unr _ (τ_mem_inertiaOff (hQ.deep i) (hQ.not_mem i))]
  · rw [sf_inr_eq_dotProduct, cobd_apply, MatRep.lin_apply, dotProduct_sub, dotProduct_mulVec, rws, Geo.rows, (line X ψ un (hQ.frob i)).vecMul_φ]; simp

theorem univ_τ : X.univ.map ψ X.τ = ψ (.of _ (X.tor X.τ)) • 1 := by rw [univ_eq]; simp [X.rep.unr _ X.τ_mem]

theorem index_eq : X.K.toSubgroup.index = 2 * ∑ u, S.a u := by
  rw [← sum_deg X.reps, Finset.mul_sum]; exact Finset.sum_congr rfl fun u _ => (if_pos (X.reps.mem u)).trans (X.degree u)

theorem card_slot : Fintype.card S.Slot = (∑ u, S.a u) * Fintype.card ν := by simp [Fintype.sum_prod_type, Finset.sum_mul, mul_comm (Fintype.card ν)]

def Coords (χ : S.X) (e : n → Ω S) : Prop := (∀ y ∈ LocalCohomologyAboveP X (evC X χ), y ∘ e = 0 → y = 0) ∧ ∀ c, ∃ y ∈ LocalCohomologyAboveP X (evC X χ), y ∘ e = c

def Large {ι : Type} (χ : S.X) (e : ι → Ω S) (Q : n → Marked p) : Prop := ∀ {V : Type} [AddCommGroup V] [Module C V] (j : V →ₗ[C] _), Injective j →
  LinearMap.range j = nrm X.τ (Coc X (evC X χ) Q) → Enough S.Slot (LinearMap.funLeft C C e ∘ₗ scaledNormalisedCochain X (evC X χ) ∘ₗ decs X ∘ₗ j) fun J => co X (evC X χ) Q J ∘ₗ j

theorem exists_large (h : χ ∈ S.clean) {e : n → Ω S} (he : Coords X χ e) {Z} (hZ : IsPrimeSet X.K Z) :
    ∃ W : Finset (Marked p), X.AreLines (Subtype.val : W → _) ∧ (∀ q ∈ W, q.w ∉ Z) ∧
      ∀ {m : Type} [Fintype m] [DecidableEq m] (Q : m → _), X.AreLines Q → (∀ q : W, ∃ i, Q i = q) → Large X χ e Q := by
  let _ := (evC X χ).toAlgebra
  have := S.charZero
  have up : IsUnit (p : C) := (NeZero.ne _).isUnit
  have d0 := den_ne X h
  obtain ⟨γ, pv⟩ := X.nonempty
  let N := (ramKer X.K.toSubgroup X.T₀).subgroupOf X.K.toSubgroup
  have nN : N.Normal := ⟨fun x m g => conj_mem_ramKer g.2 m⟩
  have τN : X.τ ∈ N := let ⟨w, a, b⟩ := X.τ_mem; I_le_ramKer _ a ⟨b, X.τ.2⟩
  have ρN : ∀ g ∈ N, X.ρ g = 1 := fun g m => mulVec_injective (funext fun t => by simpa [sub_eq_zero] using IsContCocycle.ramKer (X.rep.cobd t) X.level₀.stable m)
  have ker : ∀ {T} {G : Type} [CommGroup G] [TopologicalSpace G] [T1Space G] (f : X.K.toSubgroup →ₜ* G),
      (∀ g ∈ inertiaOff X.K.toSubgroup T, f g = 1) → ∀ g : X.K.toSubgroup, g.1 ∈ ramKer X.K.toSubgroup T → f g = 1 := fun f k g m => by
    refine (Subgroup.mem_map_iff_mem (K := f.ker) X.K.toSubgroup.subtype_injective).1 (Subgroup.topologicalClosure_minimal _ ((Subgroup.closure_le _).2 ?_)
      (X.K.isClosed.isClosedMap_subtype_val _ (isClosed_singleton.preimage f.continuous)) m)
    rintro _ ⟨w, a, g, b, x, c, rfl⟩
    exact ⟨_, f.normal_ker.conj_mem ⟨x, c.2⟩ (k _ ⟨w, a, c.1⟩) ⟨g, b⟩, rfl⟩
  have εN : ∀ g ∈ N, eps p g = 1 := ker ⟨.mk' (eps p ·.1) (by simp), (map_continuous (eps p)).comp continuous_subtype_val⟩
    fun g ⟨w, a, b⟩ => Cheb.eps_I (fun k => a (X.level₀.pPlaces_subset k)) b
  have c : Clean (Λ' X) (X.univ.map (evC X χ)) X.T (N ⊓ X.tor.ker) γ X.τ (χ (X.tor X.τ) : C) _ := {
    complex := X.complex, level := X.level, rep := (univ_rep X).base C, normal := inferInstance, line := line X _ up pv, eps_τ := εN _ τN
    scalar := by rw [univ_τ, evC_of]
    ne := fun e => X.clean_τ χ h (isOfFinOrder_iff_pow_eq_one.2 ⟨2, two_pos, by rw [sq, mul_eq_one_iff_eq_inv]; exact_mod_cast e⟩)
    deep := ⟨fun x m => ⟨Subgroup.topologicalClosure_mono (Subgroup.closure_mono (by exact fun _ ⟨w, a, b⟩ => ⟨w, fun k => a (X.sub k), b⟩)) m,
      ker _ X.tor_unr x m⟩, fun g m => εN g m.1, (X.pivot_triv γ pv).2⟩
    triv := fun g m => by rw [univ_eq]; simp [ρN g m.1, show X.tor g = 1 from m.2]
    central := fun g => ⟨by simpa [mul_assoc] using mul_mem τN (nN.conj_mem _ (inv_mem τN) g), by simp⟩
    spans := Submodule.eq_top_iff'.2 fun M => by
      obtain ⟨M, rfl⟩ : ∃ M' : Matrix ν ν A, M'.map (IsJet.r (C := C)) = M := ⟨M.map (algebraMap C A), by ext; simp⟩
      induction X.spans.ge (Submodule.mem_top (x := M)) using Submodule.span_induction with
      | mem _ h => obtain ⟨g, rfl⟩ := h; exact (Submodule.smul_mem_iff _ (χ (X.tor g)).ne_zero).1 (Submodule.subset_span ⟨g, univ_C X χ g⟩)
      | zero => simp
      | add _ _ _ _ a b => rw [Matrix.map_add _ (map_add _)]; exact add_mem a b
      | smul c _ _ a => rw [Matrix.map_smul' _ _ _ (map_mul _)]; exact Submodule.smul_mem _ _ a
    tame := fun w m => (Submodule.eq_bot_iff _).2 fun x hx => by
      obtain ⟨g, d, ε, u⟩ := X.clean_tame χ h w m
      have u : IsUnit (X.univ.map (evC X χ) g - 1) := by
        have := (u 1 one_pos).map (IsJet.r (C := C) (A := A)).mapMatrix
        rwa [pow_one, ← Geo.tw, ← univ_A, map_sub, map_one] at this
      refine vecMul_injective_of_isUnit u ?_
      simpa [MatRep.tate_apply, epsChar_eq_one ε, mulVec_transpose, vecMul_sub, sub_eq_zero] using hx g⁻¹ (w.D.inv_mem d) }
  let des : (∀ u, Loc X.K.toSubgroup (X.place u) → ν → C) →ₗ[C] ∀ u, S.H u → ν → C := ⟨⟨fun x u g => x u (de X u g), fun _ _ => rfl⟩, fun _ _ => rfl⟩
  obtain ⟨W, new, cs, H⟩ := c.exists_enough X.reps (index_eq X) (card_slot (S := S)) (fun u => (Submodule.eq_bot_iff _).2 fun x hx => by
      have := (adj_spec X (evC X χ) u x).2.symm
      rw [cobd_apply, hx _ ((X.dec_range u _).2 ⟨_, rfl⟩)] at this; simpa [d0] using this)
    (LinearMap.funLeft C C e ∘ₗ scaledNormalisedCochain X (evC X χ) ∘ₗ des) (fun c => by
      obtain ⟨y, hy, k⟩ := he.2 ((evC X χ (den X))⁻¹ • c)
      exact ⟨fun u g => part u y ((de X u).symm g), fun u => (comp_de_mem_universalCocycles_iff X _ u _).1 (by simpa using ((mem_Lc X _).1 hy u).1),
        (congrArg (· ∘ e) ((cls_iff X _ d0.isUnit hy).1 fun u => ⟨0, by simp [des]⟩)).trans ((eq_inv_smul_iff₀ d0).1 k)⟩)
    (fun x hx => by
      have := cls_iff X _ d0.isUnit (x := des x) (zero_mem _)
      rw [smul_zero] at this
      refine .trans ⟨he.1 _ (nor_mem_localCohomologyAboveP X _ fun u => (comp_de_mem_universalCocycles_iff X _ u _).2 (hx u)), congrArg (· ∘ e)⟩ (this.symm.trans ?_)
      simp only [Cls, map_zero, Pi.zero_apply, zero_add, ← toK_decompositionElement]
      exact ⟨fun h u _ => (h u).imp fun t k => (funext ((de X u).surjective.forall.2 k)).symm, fun h u => (h u trivial).imp fun t k g => congrFun k.symm _⟩) hZ
  have fr : ∀ q : W, inK X.K.toSubgroup q.1.φ ∈ X.pivots ∧ X.ρ (inK _ q.1.φ) = X.ρ γ := fun q => by
    obtain ⟨x, m, e⟩ := (cs q q.2).2
    have := c.normal.conj_mem' x m γ
    rw [Subtype.ext ((coe_φ (new.deep q)).trans e)]
    simpa [ρN x m.1, mul_assoc] using X.pivot_mul γ pv (γ⁻¹ * x * γ) this.1 this.2
  refine ⟨W, ⟨new.anti Set.subset_union_left, fun q => (cs q q.2).1, fun q => (fr q).1⟩, fun q m k => new.not_mem ⟨q, m⟩ (.inr k), fun Q hQ has V _ _ j a b => ?_⟩
  rw [show decs X = des ∘ₗ D.Cond.locs X.place from LinearMap.ext fun h => funext₂ fun u g => congrArg h (toK_decompositionElement X u g).symm]
  exact H Q _ hQ.1 (fun i => line X _ up (hQ.frob i)) (fun q => (has q).imp fun i e => ⟨e, by rw [e, (fr q).2]⟩) j a b

end ArtinSoluble.L.Crys.PositionCondition
