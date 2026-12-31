import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Ratios
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.ParallelSolutions.ParallelLoci
noncomputable section
namespace ArtinAllFields.EF.LocalAtP.RealPair
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ IsLocalRing
open scoped Classical Matrix
variable {p : ℕ} [Fact p.Prime] {O U : Type} [CommRing O] [IsScal p O] [CommRing U] [Algebra O U] {D : Setting p} {A : D.Cls} {n b : ℕ} {S : D.K.Lev} {E : Scal O}
  {𝔶 : Ideal (PlainUniversalRingEmpty O D n)} {𝔠 : Cond D.K}

theorem spans_comap {G : Type} (f : U →+* U) {𝔮 : Ideal U} [𝔮.IsPrime] {x : G → Mat n U} (e : ∀ g i k, f (x g i k) - x g i k ∈ 𝔮) (h : SpansAt x ⊤ 𝔮) :
    SpansAt x ⊤ (𝔮.comap f) := by
  obtain ⟨u, hu, h⟩ := h
  refine Summands₂.spansAt_sub (c := 0) (n := n) (y := fun g => (x g).map f) f (by omega) (by simp [sh]) ⟨u, hu, fun y m => SetLike.le_def.1 (sup_le (Submodule.span_le.2 ?_) le_sup_right) (h y m)⟩
  rintro _ ⟨g, rfl⟩
  refine (Submodule.sub_mem_iff_right _ (Submodule.mem_sup_left (Submodule.subset_span (R := U) (Set.mem_range_self (f := fun g => (x g).map f) g)))).1 (Submodule.mem_sup_right ?_)
  rw [Matrix.matrix_eq_sum_single (_ - x g)]
  exact sum_mem fun i _ => sum_mem fun k _ => by simpa using Submodule.smul_mem_smul (e g i k) (Submodule.mem_top (x := Matrix.single i k (1 : U)))

theorem sep_comap (f : U →+* U) {𝔮 : Ideal U} [𝔮.IsPrime] {P : Pl D Empty n U} (t : (P.map f).t = P.t) {g} (e : ∀ i k, f (P.r g i k) - P.r g i k ∈ 𝔮)
    (h : ((P.map (TwistedMatrixFreeness.toFrac 𝔮)).charpoly 0 g).Separable) : ((P.map (TwistedMatrixFreeness.toFrac (𝔮.comap f))).charpoly 0 g).Separable := by
  obtain ⟨r, key⟩ : ∃ r, ∀ {κ : Type} [Field κ] (f : U →+* κ), ((P.map f).charpoly 0 g).Separable ↔ f r ≠ 0 :=
    ⟨(P.charpoly 0 g).resultant (P.charpoly 0 g).derivative, fun f => by
      rw [← show (P.charpoly 0 g).map f = (P.map f).charpoly 0 g from TwistedMatrixFreeness.map_charpoly ..]; exact TwistedMatrixFreeness.sep_iff (Matrix.charpoly_monic _) f⟩
  rw [key, Ne, TwistedMatrixFreeness.toFrac_eq_zero, Ideal.mem_comap, ← TwistedMatrixFreeness.toFrac_eq_zero]
  refine (key ((TwistedMatrixFreeness.toFrac 𝔮).comp f)).1 ?_
  unfold Pl.charpoly at h ⊢
  rwa [show (P.map ((TwistedMatrixFreeness.toFrac 𝔮).comp f)).r g = (P.map (TwistedMatrixFreeness.toFrac 𝔮)).r g from Matrix.ext fun i k => (RingHom.sub_mem_ker_iff (TwistedMatrixFreeness.toFrac 𝔮)).1 (TwistedMatrixFreeness.toFrac_eq_zero.2 (e i k)),
    show (P.map ((TwistedMatrixFreeness.toFrac 𝔮).comp f)).t = (P.map (TwistedMatrixFreeness.toFrac 𝔮)).t from congrArg (TwistedMatrixFreeness.toFrac 𝔮 ∘ ·) t, Subsingleton.elim (Pl.l _) (P.map (TwistedMatrixFreeness.toFrac 𝔮)).l]

theorem toK_r_sub_mem_plainSolutionIdeal (g : D.K.G) (i k) : toK O D Empty n ((uP O D Empty n).r g i k) - (uP O D Empty n).r g i k ∈ plainSolutionIdeal O 0 D.F S := by
  have e {U : Type} [CommRing U] {P : Pl D Empty n U} {f} (e : P.map f = P.toK) : f (P.r g i k) = (P.x g).y i k := congrFun₂ ((congrArg (·.r g) e).trans (dif_pos g.2)) i k
  have x {U B : Type} [CommRing B] {P : Pl D Empty n U} {f : U → B} (h : IsPlainSolution 0 D.F B S (P.map f)) : f ((P.x g).y i k) = f (P.r g i k) := congrArg (·.y i k) (h.x g)
  have := (std_zero_F (D := D) (n := n)).isCNL_quotient_plainSolutionIdeal₂ (O := O) (S := S)
  exact Lo.mem_of_forall_isLocalHom_eq_zero inferInstance fun B _ _ _ f _ l => by rw [e map_toK_eq_toK, map_sub, x ((std_zero_F.plainSolutionIdeal_le f).1 l), sub_self]

theorem isBig_comap_toK (h : IsBig 0 A 𝔶) (le : plainSolutionIdeal O 0 D.F S ≤ 𝔶) : IsBig 0 A (𝔶.comap (toK O D Empty n)) := by
  have q := h.prime
  obtain ⟨f, e, t, r⟩ : ∃ f : PlainUniversalRingEmpty O D n →+* PlainUniversalRingEmpty O D n, 𝔶.comap (toK O D Empty n) = 𝔶.comap f ∧ (uP O D Empty n).map f = (uP O D Empty n).toK ∧
    ∀ (g : D.K.G) i k, f ((uP O D Empty n).r g i k) - (uP O D Empty n).r g i k ∈ 𝔶 := ⟨(toK O D Empty n).toRingHom, rfl, map_toK_eq_toK, fun g i k => le (toK_r_sub_mem_plainSolutionIdeal g i k)⟩
  rw [e]
  exact ⟨q.comap _, spans_comap f (fun g => r ⟨g, D.Γ_le_K g.2⟩) h.spans, fun v a => sep_comap (𝔮 := 𝔶) (P := uP O D Empty n) f (by rw [t]; rfl) (r _) (h.sep v a)⟩

theorem smooth_toK {X} (h : IsPBase 0 A 𝔶 X) (c : IsPar 𝔠 n) (h0 : ¬ 𝔠.modp) (l : ∀ S, 𝔠.ideal O (uP O D Empty n).toLoc ≤ parallelDiagonalIdeal O 0 X S) : ∀ᶠ S in far A,
    SmoothAt (plainLocalToUniversal O D Empty n) (plainLocalIdeal O D 0 D.K.G) (plainSolutionIdeal O 0 D.K.G S) ((parallelLocus 0 𝔶 𝔠 S).comap (toK O D Empty n)) := by
  obtain ⟨T, lev, U⟩ := eventually_far.1 (Lo.eventually_far_un h)
  replace U := U T lev le_rfl
  obtain ⟨_, -, ge, le, -⟩ := U.exists_diag c ((l T).trans U.core)
  have Δ := U.isLocus c.diag (le_sup_right.trans (ge.trans le))
  have big := isBig_comap_toK (h.toIsBig.mono Δ.min.1.1 Δ.le) (le_sup_left.trans Δ.min.1.2)
  have K {𝔠 S} {𝔮 : Ideal (PlainUniversalRingEmpty O D n)} (l : conditionSolutionIdeal O 0 D.F 𝔠 S ≤ 𝔮) : plainSolutionIdeal O 0 D.K.G S ≤ 𝔮.comap (toK O D Empty n) := fun _ m => l (Ideal.mem_sup_left (std_zero_F.plainSolutionIdeal_le_comap_toK m))
  filter_upwards [far_ge lev, far_isLevel, Lo.eventually_far_un h, IsBig.free std_zero_K_G lev big (K Δ.min.1.2) fun _ m => h0 (Δ.p_mem.1 (by simpa using m))] with S ge lev U fr
  have Z := U.isLocus c ((l S).trans U.core)
  replace ge : conditionSolutionIdeal O 0 D.F 𝔠.diag S ≤ _ := (sup_le_sup_right (std_zero_F.anti ge) _).trans Δ.min.1.2
  refine (FreeAt.smoothAt std_zero_K_G lev.1 big.prime (K ge) (fun v m w => big.sep v ((lev.1.mem _ (S.mem_primes.1 m)).resolve_left w)) fr).mono
    (Z.min.1.1.comap _) (K Z.min.1.2) (Ideal.comap_mono ?_)
  rw [U.locus_eq c Δ.min.1.1 ge Δ.le Δ.avoids]; exact sat_le Δ.min.1.1 (Lo.pall_le_pall_diag.trans ge) le_rfl

theorem avoids_open {P : Par D.K n U} {𝔭 : Ideal U} (_ : 𝔭.IsPrime) (h : P.Avoids O 1 𝔭) : ∃ u ∉ 𝔭, ∀ 𝔮 : Ideal U, u ∉ 𝔮 → P.Avoids O 1 𝔮 := by
  have key {ι : Type} [Finite ι] {f : ι → U} (h : ∀ a, f a ∉ 𝔭) : ∃ u ∉ 𝔭, ∀ a, f a ∣ u :=
    have := Fintype.ofFinite ι
    ⟨∏ a, f a, 𝔭.primeCompl.prod_mem fun a _ => h a, fun a => Finset.dvd_prod_of_mem f (Finset.mem_univ a)⟩
  choose g hg using fun a : WildPrime D.K × {i : Fin (n + 1) × Fin (n + 1) // i.1 ≠ i.2} => h a.1 a.2.2
  obtain ⟨u, hu, d⟩ := key hg
  exact ⟨u, hu, fun 𝔮 m v i k ne => ⟨_, mt (𝔮.mem_of_dvd (d (v, ⟨(i, k), ne⟩))) m⟩⟩

theorem tied_le_z {P : Loc D.K (n + n + 1) U} : (tied₀ D b n).ideal O P ≤ (Bases.zCond D 0 n b).ideal O P := Ideal.span_mono fun _ => fun
  | .w => .w
  | .tri v g i k a => .tri v g i k a
  | .chr v g i => .chr v g i
  | .tors v g j a => .tors v g j a
  | .wt v g i h a c => .wt v g i h a c
  | .zero j a => .zero j a
  | .cut v g i k a => .cut v g i k a
  | .half v g i k a c => .half v g i k (.inl a) c
  | .tie v g i k a => .tie v g i k (.inl a)

theorem block_leg (le : b + 2 * D.b ≤ n) {z : PlainUniversalRingEmpty O D (n + n + 1) →ₐ[O] E.Λ} (l : IsLocalHom z) (fl : IsFlaggedDatum D.F (locAt z)) (t : Tied (locAt z)) (i) :
    z.comp (blockP O D _ (leg n b i)) = (z.comp (subSolutionHom O D _ 0 n)).comp (blockP O D n b) := by
  have le' (i) : leg n b i + 2 * D.b ≤ n + n + 1 := by have := leg_cases (n := n) (b := b) i; omega
  have s : (uB O D).map ((subSolutionHom O D (n + n + 1) 0 n).comp (blockP O D n b)) = (uP O D Empty _).block D b := by
    have k {B : Type} [CommRing B] (P : Pl D Empty (n + n + 1) B) : (P.sub 0 n).block D b = P.block D b := fst_block le P.toLoc P.w
    rw [map_block le, ← k]
    exact congrArg (·.block D b) (Pl.map_hom (O := O) (Pl.sub_mem (c := 0) (k := n) (P := uP O D Empty (n + n + 1)) Pl.uP_mem' (by omega)))
  have e : (uB O D).map (z.comp (blockP O D _ (leg n b i))) = (uB O D).map ((z.comp (subSolutionHom O D _ 0 n)).comp (blockP O D n b)) := by
    refine (map_block (le' i) z).trans (.trans ?_ ((congrArg (Blk.map z) s).trans (block_map z.toRingHom _)).symm)
    show (locAt z).block D _ = (locAt z).block D (leg n b 0)
    generalize locAt z = C at fl t
    have δ (v g x) : C.δ v g x = nrm C v g x x := by rw [fl.low v g x x le_rfl, if_pos rfl]
    refine Blk.ext rfl (funext₃ fun v g a => ?_) (funext₂ fun v g => ?_)
    · simp only [Loc.block, δ, sh_leg le, t.c v v.2, if_true]
    · rw [fl.block (le' i), fl.block (le' 0)]; exact congrArg _ (Matrix.ext fun _ _ => by simp only [Matrix.submatrix_apply, sh_leg le, t.c v v.2, if_true])
  have := loc_comp l (blockP O D _ (leg n b i))
  exact Ser.hom_ext _ _ fun a => by simpa only [Rep.blk_co_map, uB, Rep.blk_co_of] using congrArg (·.co a) e

end ArtinAllFields.EF.LocalAtP.RealPair
