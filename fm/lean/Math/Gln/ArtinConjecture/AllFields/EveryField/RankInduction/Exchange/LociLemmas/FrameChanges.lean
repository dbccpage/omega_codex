import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.FlaggedLoci.TangentVectors
import Gln.ArtinConjecture.AllFields.EveryField.RankInduction.Exchange.Defs
noncomputable section
open scoped Classical
namespace ArtinAllFields.EF.RankInduction₂.LociLemmas
open ArtinSoluble ArtinSoluble.CA Gal Filter IsLocalRing Ideal.Quotient
set_option linter.unusedSectionVars false
variable {p n : ℕ} [Fact p.Prime] {O R B : Type} [CommRing O] [IsScal p O] {D : Setting p} {S : D.K.Lev} [CommRing R] [Algebra O R] [CommRing B] [Algebra O B]
  {W W' : WildPrime D.K → ℕ → Option ℤ} {Z Z' : WildPrime D.K → Set ℕ}

variable (W Z) in
def cnd : Cond D.K := { wt := W, cut := Z }

variable (W Z) in
structure Sat (P : Loc D.K n R) (f : R →ₐ[O] B) : Prop where
  w : f P.w = 0
  tri : ∀ v g, (P.c v g).y.map f ∈ tri n B (up v.1)
  chr : ∀ v g i, f ((P.c v g).y i i) = f (P.δ v g i)
  tors : ∀ (v : WildPrime D.K) (g : Dec v.1) j, ↑g ∈ Tors v.1 → f ((P.c v g).e j) = 0
  wt : ∀ (v : WildPrime D.K) (g : Dec v.1) (i : Fin (n + 1)) h, W v i = some h → g.1.1 ∈ v.1.place.I → f (P.δ v g i) = epow O g.1 h
  cut : ∀ (v g) (i k : Fin (n + 1)), Across (Z v) i k → f ((P.c v g).y i k) = 0

theorem ideal_le {P : Loc D.K n R} {f : R →ₐ[O] B} : (cnd W Z).ideal O P ≤ RingHom.ker f ↔ Sat W Z P f := by
  refine ⟨fun l => ?_, fun s => Ideal.span_le.2 fun r e => ?_⟩
  · have e {r} (h : (cnd W Z).Eqn O P r) : f r = 0 := l h.mem
    exact ⟨e .w, fun v g i k o => e (.tri v g i k o), fun v g i => by simpa [sub_eq_zero] using e (.chr v g i), fun v g j h => e (.tors v g j h),
      fun v g i h a b => by simpa [sub_eq_zero] using e (.wt v g i h a b), fun v g i k a => e (.cut v g i k a)⟩
  cases e with
  | w => exact s.w
  | tri v g i k a => exact s.tri v g i k a
  | chr v g i => simp [s.chr]
  | tors v g j a => exact s.tors v g j a
  | wt v g i h a b => simp [s.wt v g i h a b]
  | zero j a => exact a.elim
  | cut v g i k a => exact s.cut v g i k a
  | half v g i k a _ => exact a.elim
  | tie v g i k a => exact a.elim
  | modp a b c => exact b.elim

theorem sat_of {f : 𝒰 O D.K n →ₐ[O] B} (l : (cnd W Z).all O n S ≤ RingHom.ker f) : Sat W Z (uS O D.K n).toLoc f := ideal_le.1 (le_sup_right.trans l)
theorem sat_loc {f : 𝕃 O D.K n →ₐ[O] B} (l : (cnd W Z).loc O n ≤ RingHom.ker f) : Sat W Z (uL O D.K n) f := ideal_le.1 (le_sup_right.trans l)
theorem ker_mk (I : Ideal R) : RingHom.ker (mkₐ O I) = I := Ideal.mk_ker
theorem ideal_mono (P : Loc D.K n R) (h : ∀ v, Z v ⊆ Z' v) : (cnd W Z).ideal O P ≤ (cnd W Z').ideal O P :=
  have s := ideal_le.1 (ker_mk (O := O) ((cnd W Z').ideal O P)).ge
  (ideal_le.2 ⟨s.w, s.tri, s.chr, s.tors, s.wt, fun v g i k ⟨j, m, a⟩ => s.cut v g i k ⟨j, h v m, a⟩⟩).trans (ker_mk _).le
theorem loc_of {𝔠 : Cond D.K} {f : 𝒰 O D.K n →ₐ[O] B} (l : 𝔠.all O n S ≤ RingHom.ker f) : 𝔠.loc O n ≤ RingHom.ker (f.comp (toLoc O D.K n)) :=
  sup_le (fun _ m => l (Ideal.mem_sup_left (localIdeal_le_comap_solutionIdeal m))) fun _ m => l (Ideal.mem_sup_right (FlaggedLoci.map_ideal.le (Ideal.mem_map_of_mem _ m)))

def permCo (σ : CharacterOrdering D n) : TCo D.K n → TCo D.K n | .par (.δ v g i) => .par (.δ v g (σ v i)) | a => a
theorem perm_co (σ : CharacterOrdering D n) (P : Dat D.K n B) (a) : Dat.co { P with δ := fun v g i => P.δ v g (σ v i) } a = P.co (permCo σ a) := by
  rcases a with (_ | _) | _ | _ <;> rfl
theorem permuteCharacters_X (σ : CharacterOrdering D n) (a) : permuteCharacters O σ (Ser.X O a) = Ser.X O (permCo σ a) :=
  have e (a) := (perm_co σ (uT O D.K n) a).trans (Rep.dat_co_of _ _)
  (Ser.ev_X (fun a => by rw [e]; exact Ser.X_mem _) a).trans (e a)
theorem perm_mul (σ τ : CharacterOrdering D n) : permuteCharacters O (σ * τ) = (permuteCharacters O σ).comp (permuteCharacters O τ) := Ser.hom_ext _ _ fun a => by
  simp only [AlgHom.comp_apply, permuteCharacters_X]; rcases a with (_ | _) | _ | _ <;> rfl
theorem perm_one : permuteCharacters O (1 : CharacterOrdering D n) = .id _ _ := Ser.hom_ext _ _ fun a => by rw [permuteCharacters_X]; rcases a with (_ | _) | _ | _ <;> rfl
theorem perm_inv {σ τ : CharacterOrdering D n} (h : σ * τ = 1) (r) : permuteCharacters O σ (permuteCharacters O τ r) = r := by rw [← AlgHom.comp_apply, ← perm_mul, h, perm_one]; rfl
theorem permuteCharacters_delta (σ : CharacterOrdering D n) (v g i) : permuteCharacters O σ ((uT O D.K n).δ v g i) = (uT O D.K n).δ v g (σ v i) := by simp [uT, Dat.of, Par.of, permuteCharacters_X, permCo]
theorem data_δ (v g i) : data O D.K n ((uT O D.K n).δ v g i) = (uS O D.K n).δ v g i := by
  simpa only [Dat.map_toPar, Par.map_δ, Sol.dat] using congrArg (·.δ v g i) (map_data (O := O) (F := D.K) (n := n))
theorem data_X (f : 𝒰 O D.K n →ₐ[O] B) (a) : f (data O _ n (Ser.X O a)) = ((uS O D.K n).map f).dat.co a := by
  rw [show ((uS O D.K n).map f).dat = (uS O D.K n).dat.map f from Sol.dat_map _ f.toRingHom, Rep.dat_co_map, ← map_data, Rep.dat_co_map, uT, Rep.dat_co_of]

theorem hom_conj [IsLocalRing B] {G : Type} [Group G] [TopologicalSpace G] {t} {x : G → El n B} (h : RankInduction₂.IsHom t x) {a b} (e : groupLaw₂ t a b = 1) (e' : groupLaw₂ t b a = 1) :
    RankInduction₂.IsHom t fun g => groupLaw₂ t b (groupLaw₂ t (x g) a) := by
  refine ⟨by simp [h.one, e'], fun g k => ?_, fun c => isCont_self_iff.2 fun m g => ?_⟩
  · simp only [h.mul, groupMul_assoc]; rw [← groupMul_assoc t a b, e, one_groupMul]
  filter_upwards [eventually_all.2 fun c => isCont_self_iff.1 (h.cont c) m g] with k H
  simp only [← Ideal.Quotient.eq, ← Rep.val_map] at H ⊢
  simp only [map_groupMul]
  rw [← Rep.of_val ((x k).map _), funext H, Rep.of_val]

theorem exists_prod {G ι : Type} [Group G] (χ : ι → G →* B) (s : Finset ι) : ∃ μ : G →* B, ∀ g, ∏ i ∈ s, χ i g = μ g := ⟨∏ i ∈ s, χ i, by simp⟩

variable [IsCNL B]

theorem exists_frame (f : 𝒰 O D.K n →ₐ[O] B) [L : IsLocalHom f] (l : (cnd W Z).all O n S ≤ RingHom.ker f) (ht : ∀ j x, f ((uS O D.K n).t j) * x = 0 → x = 0)
    (π : CharacterOrdering D n) (y : ∀ v : WildPrime D.K, Dec v.1 → Mat n B) {I : Ideal B} (le : I ≤ maximalIdeal B)
    (e : ∀ v, ∃ N : Mat n B, (∀ i k, N i k ∈ I) ∧ ∀ g, triangularAlgebraMul (f ∘ (uS O D.K n).t) (((uS O D.K n).c v g).y.map f) (1 + N) = triangularAlgebraMul (f ∘ (uS O D.K n).t) (1 + N) (y v g))
    (tr : ∀ v g, y v g ∈ tri n B (up v.1)) (dg : ∀ v g i, y v g i i = f ((uS O D.K n).δ v g (π v i))) (hW : ∀ v (i : Fin (n + 1)), W' v i = W v (π v i))
    (hZ : ∀ v g (i k : Fin (n + 1)), Across (Z' v) i k → y v g i k = 0) :
    ∃ f' : 𝒰 O D.K n →ₐ[O] B, (cnd W' Z').all O n S ≤ RingHom.ker f' ∧ (∀ r, f r - f' r ∈ I) ∧ (∀ r, f' (data O _ n r) = f (data O _ n (permuteCharacters O π r))) ∧
      ∀ v g i k, f' (((uS O D.K n).c v g).y i k) = y v g i k := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have s := sat_of l
  obtain ⟨P, hP⟩ : ∃ P, P = (uS O D.K n).map f := ⟨_, rfl⟩
  have H : IsSol S P := hP ▸ (sols_le_ker f).1 (le_sup_left.trans l)
  have Pδ (v g i) : f ((uS O D.K n).δ v g i) = P.δ v g i := by rw [hP, Sol.map_toLoc, Loc.map_toPar, Par.map_δ]
  have Py (v g) : ((uS O D.K n).c v g).y.map f = (P.c v g).y := by rw [hP]; rfl
  have Pt : f ∘ (uS O D.K n).t = P.t := by rw [hP]; rfl
  have ht : ∀ j x, P.t j * x = 0 → x = 0 := Pt ▸ ht
  simp only [Pδ, Py, Pt] at dg e
  have := isLocalHom_of_le_jacobson_bot I (le.trans (maximalIdeal_le_jacobson _))
  have K (v) : ∃ a b : El n B, groupLaw₂ P.t a b = 1 ∧ groupLaw₂ P.t b a = 1 ∧ a.map (Ideal.Quotient.mk I) = 1 ∧ ∀ g, (groupLaw₂ P.t b (groupLaw₂ P.t (P.c v g) a)).y = y v g := by
    obtain ⟨N, m, e⟩ := e v
    have o : El.map (Ideal.Quotient.mk I) ⟨1 + N, 0⟩ = 1 := by ext i k <;> simp [Matrix.one_apply, fun i k => eq_zero_iff_mem.2 (m i k)]
    obtain ⟨b, ab, ba⟩ : ∃ b, groupLaw₂ P.t ⟨1 + N, 0⟩ b = 1 ∧ groupLaw₂ P.t b ⟨1 + N, 0⟩ = 1 := isUnit_iff_exists.1 ((TriangularMonoid.isUnit_iff P.t (g := ⟨1 + N, 0⟩)).2
      ⟨.of_map (Ideal.Quotient.mk I) _ (by rw [RingHom.map_det, RingHom.mapMatrix_apply, map_toMat, ← El.map_y, o]; simp),
        fun j => .of_map (Ideal.Quotient.mk I) _ (by rw [Rep.map_a, o]; simp)⟩)
    refine ⟨_, b, ab, ba, o, fun g => (congrArg (triangularAlgebraMul P.t b.y) (e g)).trans ((orderMul_assoc P.t _ _ _).symm.trans ?_)⟩
    exact (congrArg (triangularAlgebraMul P.t ·.y _) ba).trans (one_orderMul _ _)
  choose a b ab ba a1 hy using K
  let Q : Sol D.K n B := ⟨⟨⟨P.w, fun v g i => P.δ v g (π v i)⟩, P.t, fun v g => groupLaw₂ P.t (b v) (groupLaw₂ P.t (P.c v g) (a v))⟩, P.x, P.η, fun v => groupLaw₂ P.t (P.j v) (a v)⟩
  have hy (v g) : (Q.c v g).y = y v g := hy v g
  have c1 (v g) : (Q.c v g).map (Ideal.Quotient.mk I) = (P.c v g).map (Ideal.Quotient.mk I) := by
    have := congrArg (El.map (Ideal.Quotient.mk I)) (ab v)
    rw [map_groupMul, a1, one_groupMul, El.map_one] at this
    simp only [Q, map_groupMul, this, a1, one_groupMul, groupMul_one]
  have near (c) : f (Ser.X O c) - Q.co c ∈ I := by
    rw [← Ideal.Quotient.eq, show f (Ser.X O c) = P.co c by rw [hP, Rep.sol_co_map, uS, Rep.sol_co_of]]
    rcases c with ((_ | ⟨v, g, i⟩) | _ | _) | _ | _ | _ <;> simp only [Sol.co, Loc.co, Par.co, ← Rep.val_map, c1] <;> try simp only [Q, map_groupMul, a1, groupMul_one]
    have := congr(($(c1 v g)).y i i)
    simp only [El.map_y, Matrix.map_apply, hy, dg] at this
    rw [map_sub, map_sub, this, ← Py, Matrix.map_apply, s.chr, Pδ]
  have mem (a) : Q.co a ∈ maximalIdeal B := (Submodule.sub_mem_iff_right _ ((Ser.isLocalHom_iff f).1 L a)).1 (le (near a))
  have X (a) : Q.hom O (Ser.X O a) = Q.co a := Ser.ev_X mem a
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [X]; exact mem a
  have E := Sol.map_hom (O := O) mem
  generalize Q.hom O = f' at X this E
  have ey (v g i k) : f' (((uS O D.K n).c v g).y i k) = y v g i k := congr((($E).c v g).y i k).trans (by rw [hy])
  have eδ (v g i) : f' ((uS O D.K n).δ v g i) = f ((uS O D.K n).δ v g (π v i)) := by
    rw [Pδ, ← Par.map_δ f', ← Loc.map_toPar, ← Sol.map_toLoc, E]
  have HQ : IsSol S Q := by
    refine ⟨⟨fun v i => H.chr v _, fun v => hom_conj (H.comp v) (ab v) (ba v), fun v g h => ⟨?_, fun j => ?_⟩⟩, H.rep, H.unr, H.chart, H.η_zero, fun v g => ?_⟩
    · simpa [Q, toMat_orderMul, (H.tors v g h).1] using congr((toMat P.t ($(ba v)).y).det)
    · simpa [Q, (H.tors v g h).2] using congr(($(ba v)).a P.t j)
    · simp only [Q]; rw [← groupMul_assoc, H.frame, groupMul_assoc, groupMul_assoc, ← groupMul_assoc _ (a v), ab, one_groupMul]
  refine ⟨f', sup_le ((sols_le_ker f').2 (E ▸ HQ)) (ideal_le.2 ⟨congr(($E).w).trans (congr(($hP).w).trans s.w), fun v g i k o => (ey ..).trans (tr v g i k o), fun v g i => by rw [ey, eδ, dg, Pδ],
    fun v g j h => congr((($E).c v g).e j).trans (ht j _ ?_), fun v g i h a b => by rw [eδ, s.wt v g _ h (hW v i ▸ a) b], fun v g i k a => (ey ..).trans (hZ v g i k a)⟩),
    Ser.sub_mem _ _ fun a => by rw [X]; exact near a, ?_, ey⟩
  · have := (HQ.tors v g h).2 j
    rwa [El.a, hy, minor_tri _ (tr v g), Finset.prod_eq_one fun i _ => (dg v g i).trans ((H.chr v _).tors g h), sub_eq_self] at this
  · have := Rep.local_comp f' (data O D.K n)
    refine DFunLike.congr_fun (Ser.hom_ext (f'.comp (data O _ n)) (f.comp ((data O _ n).comp (permuteCharacters O π))) fun c => ?_)
    simp only [AlgHom.comp_apply, permuteCharacters_X, data_X, E, ← hP]
    exact perm_co π P.dat c

variable (O) in
def diagonalCharacterMinor (v : WildPrime D.K) (j : Fin n) (g : Dec v.1) : 𝕃 O D.K n := ∏ i : Fin (n + 1) with j.1 < i.1, (uL O D.K n).δ v g i
variable (O n D) in
def fixed : Set (𝕃 O D.K n) := {r | ∃ j, r = (uL O D.K n).t j ∨ ∃ v g, r = ((uL O D.K n).c v g).e j * diagonalCharacterMinor O v j g⁻¹}

variable {f f' : 𝕃 O D.K n →ₐ[O] B} [L : IsLocalHom f] (l : (cnd W Z).loc O n ≤ RingHom.ker f)
include l

theorem exists_monoidHom_minor (v : WildPrime D.K) (j : Fin n) : ∃ μ : Dec v.1 →* B, ∀ g, f (diagonalCharacterMinor O v j g) = μ g := by
  obtain ⟨μ, h⟩ := exists_prod (FlaggedLoci.chr l v) {i | j.1 < i.1}
  exact ⟨μ, fun g => by simp only [← h, diagonalCharacterMinor, map_prod, FlaggedLoci.chr_apply]⟩

theorem loc_ext (l' : (cnd W' Z').loc O n ≤ RingHom.ker f') (fx : ∀ r ∈ fixed n O D, f r = f' r)
    (e : ∀ v g i k, f (((uL O D.K n).c v g).y i k) = f' (((uL O D.K n).c v g).y i k)) : f = f' := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have d (v g i) : f ((uL O D.K n).δ v g i) = f' ((uL O D.K n).δ v g i) := by rw [← FlaggedLoci.y_diag l, e, FlaggedLoci.y_diag l']
  refine Ser.hom_ext _ _ ?_
  rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩)
  · exact (sat_loc l).w.trans (sat_loc l').w.symm
  · simpa [uL, Loc.of, Par.of] using d v g i
  · exact fx _ ⟨j, .inl rfl⟩
  · simpa [uL, Loc.of, ElementCoordinate.of, Matrix.one_apply] using e v g i k
  · obtain ⟨μ, h⟩ := exists_monoidHom_minor l v j
    have := fx _ ⟨j, .inr ⟨v, g, rfl⟩⟩
    rw [map_mul, map_mul, show f' (diagonalCharacterMinor O v j g⁻¹) = f (diagonalCharacterMinor O v j g⁻¹) by simp only [diagonalCharacterMinor, map_prod, d], h] at this
    exact ((Group.isUnit _).map μ).mul_right_cancel this

theorem exists_redo (π : WildPrime D.K → Fin (n + 1) → Fin (n + 1)) (y : ∀ v : WildPrime D.K, Dec v.1 →* Mat n B) (tr : ∀ v g, y v g ∈ tri n B (up v.1))
    (dg : ∀ v g i, y v g i i = FlaggedLoci.chr l v (π v i) g) (cont : ∀ v i k, IsCont B (y v · i k)) (m : ∀ v g i k, i ≠ k → y v g i k ∈ maximalIdeal B)
    (hW : ∀ v (i : Fin (n + 1)) h, W v i = some h → W v (π v i) = some h) (hZ : ∀ v g (i k : Fin (n + 1)), Across (Z' v) i k → y v g i k = 0) :
    ∃ f' : 𝕃 O D.K n →ₐ[O] B, IsLocalHom f' ∧ (cnd W Z').loc O n ≤ RingHom.ker f' ∧ (∀ r ∈ fixed n O D, f' r = f r) ∧ ∀ v g i k, f' (((uL O D.K n).c v g).y i k) = y v g i k := by
  have := FlaggedLoci.analyticLocalRing_of_isLocalHom f
  have s := sat_loc l
  have H := FlaggedLoci.isLoc l
  choose μ hμ using exists_monoidHom_minor l
  choose ν hν using fun (v : WildPrime D.K) (j : Fin n) => exists_prod (fun i => FlaggedLoci.chr l v (π v i)) {i | j.1 < i.1}
  let Q : Loc D.K n B := ⟨⟨0, fun v g i => FlaggedLoci.chr l v (π v i) g⟩, fun j => f ((uL O D.K n).t j), fun v g => ⟨y v g, fun j => f (((uL O D.K n).c v g).e j) * μ v j g⁻¹ * ν v j g⟩⟩
  have fm := (Ser.isLocalHom_iff f).1 L
  have δm (v g i) : FlaggedLoci.chr l v i g - 1 ∈ maximalIdeal B := by simpa [FlaggedLoci.chr_apply, uL, Loc.of, Par.of] using fm (.par (.δ v g i))
  have mem : ∀ a, Q.co a ∈ maximalIdeal B := by
    rintro ((_ | ⟨v, g, i⟩) | j | ⟨v, g, ⟨i, k⟩ | j⟩)
    exacts [zero_mem _, δm _ _ _, fm (.t j), if e : i = k then by simpa [Q, Loc.co, ElementCoordinate.val, e, dg] using δm v g _ else by simpa [Q, Loc.co, ElementCoordinate.val, e] using m v g i k e,
      Ideal.mul_mem_right _ _ (Ideal.mul_mem_right _ _ (fm (.c v g (.e j))))]
  have : IsLocalHom (Q.hom O) := (Ser.isLocalHom_iff _).2 fun a => by rw [Loc.hom, Ser.ev_X mem]; exact mem a
  have E := Loc.map_hom (O := O) mem
  generalize Q.hom O = f' at this E
  have ey (v g i k) : f' (((uL O D.K n).c v g).y i k) = y v g i k := congr((($E).c v g).y i k)
  have ee (v g j) : f' (((uL O D.K n).c v g).e j) = f (((uL O D.K n).c v g).e j) * μ v j g⁻¹ * ν v j g := congr((($E).c v g).e j)
  have eδ (v g i) : f' ((uL O D.K n).δ v g i) = FlaggedLoci.chr l v (π v i) g := congr(($E).δ v g i)
  refine ⟨f', this, sup_le ?_ (ideal_le.2 ⟨congr(($E).w), fun v g i k o => (ey ..).trans (tr v g i k o), fun v g i => by rw [ey, eδ, dg],
    fun v g j h => by simp [ee, s.tors v g j h], fun v g i h a b => (eδ ..).trans (s.wt v g _ h (hW v i h a) b), fun v g i k a => (ey ..).trans (hZ v g i k a)⟩), ?_, ey⟩
  · rw [locs_le_ker_iff_isLoc, E]
    refine ⟨fun v i => H.chr v _, fun v => ⟨El.ext (y v).map_one (funext fun j => mul_eq_zero_of_left (mul_eq_zero_of_left (congrArg (·.e j) (H.comp v).one) _) _),
      fun g h => El.ext (((y v).map_mul g h).trans (triangularAlgebraMul_eq_mul_of_triangular _ (tr v g) (tr v h)).symm) (funext fun j => ?_), ?_⟩, fun v g h => ?_⟩
    · have q := congrArg (·.e j) ((H.comp v).mul g h)
      have inv (g) : μ v j g * μ v j g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
      simp only [diagonalCharacterMinor, map_prod] at hμ
      simp only [groupLaw₂, Loc.map_c, Loc.map_t, El.map_y, El.map_e, Function.comp_apply, defect_tri _ (s.tri v g) (s.tri v h), minor_tri _ (s.tri v _), Matrix.map_apply, s.chr, hμ] at q
      simp only [Q, groupLaw₂, defect_tri _ (tr v g) (tr v h), minor_tri _ (tr v _), dg, hν, q, mul_inv_rev, map_mul]
      linear_combination ν v j g * ν v j h * (f (((uL O D.K n).c v h).e j) * μ v j h⁻¹ * inv g + f (((uL O D.K n).c v g).e j) * μ v j g⁻¹ * inv h)
    · rintro (⟨i, k⟩ | j)
      · exact (cont v i k).sub (.const _)
      · simp only [Q, ElementCoordinate.val, ← hμ, ← hν, diagonalCharacterMinor, map_prod]
        exact (((H.comp v).cont (.e j)).mul (.prod _ fun i _ => (H.chr v i).cont.comp continuous_inv)).mul (.prod _ fun i _ => FlaggedLoci.chr_cont l v _)
    · have o (i) : FlaggedLoci.chr l v i g = 1 := (H.chr v i).tors g h
      simp [Q, El.a, FlaggedLoci.det_tri _ (tr v g), minor_tri _ (tr v g), dg, o, s.tors v g _ h]
  · rintro _ ⟨j, rfl | ⟨v, g, rfl⟩⟩
    · exact congr(($E).t j)
    · rw [map_mul, map_mul, hμ, ee]; simp only [diagonalCharacterMinor, map_prod, eδ, hν]
      rw [mul_assoc, ← map_mul, mul_inv_cancel, map_one, mul_one]

end ArtinAllFields.EF.RankInduction₂.LociLemmas
