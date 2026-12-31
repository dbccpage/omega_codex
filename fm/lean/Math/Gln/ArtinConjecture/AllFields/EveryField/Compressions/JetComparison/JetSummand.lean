import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.OrdinaryRatio
import Gln.ArtinConjecture.AllFields.EveryField.LocalAtP.RealPair.Jets
noncomputable section
namespace ArtinAllFields.EF.Rat.JetComparison
open ArtinSoluble ArtinSoluble.CA Gal RankInduction₂ LocalAtP Filter IsLocalRing
open scoped Classical
variable {p : ℕ} [Fact p.Prime] {O B B' : Type} [CommRing O] [IsScal p O] [CommRing B] [CommRing B'] {D : Setting p} {n k b m : ℕ} {S : D.K.Lev}
  {E : LocalAtP.Scal O} {R : ArtinLocalAlgebra E.κ} {V : ℕ → Ideal (𝔹 O D)}

theorem plainSolutionIdeal_le_onC : plainSolutionIdeal O 0 D.K.G S ≤ onC V S m n b := le_sup_left.trans le_sup_left
theorem onC_le (h : Antitone V) (l : k ≤ m) : onC V S m n b ≤ onC V S k n b := sup_le_sup_left (Ideal.map_mono (h l)) _

theorem block_map (f : B →+* B') (P : Loc D.K n B) : (P.block D b).map f = (P.map f).block D b := by
  have t : f ∘ blockParameter₂ b (2 * D.b) P.t = blockParameter₂ b _ (f ∘ P.t) := funext fun j => by simp [blockParameter₂, apply_dite f]
  refine Blk.ext rfl rfl (funext₂ fun v g => ?_)
  simp only [Blk.map, Loc.block]
  split_ifs <;> simp only [Matrix.transpose_map, map_toMat, t] <;> rfl

theorem block_sub (h : b + 2 * D.b ≤ k) (P : Loc D.K n B) : (P.sub 0 k).block D b = P.block D b := by
  simp [Loc.block, Loc.sub, Par.sub, submatrixElement, Function.comp_def, Summands₂.sh_sh h, Summands₂.blockParameter_blockParameter h]

theorem onC_sub (h : b + 2 * D.b ≤ k) (lt : k < n) (x : Tay E (PlainUniversalRingEmpty O D n) R) (loc : IsLocalHom x.pt) (l : onC V S m n b ≤ x.ker) (t : x.sol.t ⟨k, lt⟩ = 0) :
    onC V S m k b ≤ (x.comp (subSolutionHom O D n 0 k)).ker := by
  have le : 0 + k ≤ n := by omega
  have e : (uP O D Empty k).toLoc.map (subSolutionHom O D n 0 k) = (uP O D Empty n).toLoc.sub 0 k := congrArg (fun P : Pl D Empty k _ => P.toLoc) (LocalAtP.NearRatio.map_subSolutionHom (O := O) le)
  have s : plainSolutionIdeal O 0 D.K.G S ≤ (x.comp (subSolutionHom O D n 0 k)).ker := plainSolutionIdeal_sub RealPair.std_zero_K_G le (plainSolutionIdeal_le_onC.trans l) fun j a => by
    obtain rfl : j = ⟨k, lt⟩ := Fin.ext (by simpa [ends] using a)
    exact t
  generalize subSolutionHom O D n 0 k = φ at *
  have bl : φ.comp (blockP O D k b) = blockP O D n b := by
    refine (Blk.hom_map _).symm.trans (congrArg (Blk.hom O) ?_)
    rw [← block_sub h, ← e]
    exact (congrArg (Blk.map φ) (Blk.map_hom (RankInduction₂.Rep.block_mem D (P := (uP O D Empty k).toLoc) (fun a => Pl.uP_mem' (.inl (.loc a))) h))).trans (block_map φ.toRingHom _)
  have tr {r r'} (a : BlockTri D b (uP O D Empty n).toLoc r') (e : φ r = r') : x.f (φ r) = 0 :=
    e ▸ l (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span a)))
  have v (i : Fin (k + 1)) : (sh 0 i : Fin (n + 1)).1 = i := (Summands₂.sh_val le i).trans (zero_add _)
  refine sup_le (sup_le s (Ideal.span_le.2 fun r a => ?_)) (Ideal.map_le_iff_le_comap.2 fun r a => ?_)
  · cases a with
    | tri u g i j o w => exact tr (.tri u g (sh 0 i) (sh 0 j) (by simpa only [Out, Fin.lt_def, v] using o) (by rwa [v, v])) (congrArg (fun P => (P.c u g).y i j) e)
    | chr u g i w => exact tr (.chr u g (sh 0 i) (by rwa [v])) ((map_sub ..).trans (congrArg (fun P => (P.c u g).y i i - P.δ u g i) e))
    | tors u g j =>
      have : IsLocalHom (x.comp φ).pt := LocalAtP.NearRatio.loc_comp loc φ
      exact congrFun (((RealPair.std_zero_K_G.jet_iff (x.comp φ)).1 s).c_e u g) j
  · exact (congrArg x.f (DFunLike.congr_fun bl r)).trans (l (Ideal.mem_sup_right (Ideal.mem_map_of_mem _ a)))

theorem comp_forgetW_eq_self {z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ} (l : IsLocalHom z) (w : z (uP O D Empty n).w = 0) : z.comp (noW O D n) = z := by
  have k (a) : Pl.co { uP O D Empty n with w := 0 } a = if a = .inl (.loc (.par .w)) then 0 else (uP O D Empty n).co a := by
    rcases a with ((((_ | _) | _ | _) | _ | _ | _) | _) <;> first | exact (if_pos rfl).symm | exact (if_neg (by simp)).symm
  refine (Ser.hom_ext z _ fun a => ?_).symm
  rw [AlgHom.comp_apply, noW, Pl.hom, Ser.ev_X fun a => by rw [k]; split_ifs; exacts [zero_mem _, Pl.uP_mem' a], k]
  split_ifs with h
  · rw [h, map_zero]; exact w
  · rw [uP, Pl.co_of]

theorem mat_turn (x : Tay E (PlainUniversalRing O D Unit n) R) :
    (x.comp (((uP O D Unit n).turn ((uP O D Unit n).l ())).hom O)).sol.mat = (x.comp (((uP O D Unit n).toChain 0).hom O)).sol.mat := by
  rw [RealPair.sol_turnHom, RealPair.sol_comp x (Pl.toChain_mem isAssociativeExponents_zero Pl.uP_mem'), Pl.toChain_map]
  exact funext fun g => congrArg (toMat x.sol.t) (by ext; simp [Pl.turn, Pl.toChain, Pl.push, scale])

theorem t_eq {G : Type} {r : G → Mat n B} {u : B} (s : ∀ y, u • y ∈ Submodule.span B (.range r)) (f : B →+* B') (un : IsUnit (f u)) {t t' : Fin n → B'}
    (h : ∀ a b, triangularAlgebraMul t ((r a).map f) ((r b).map f) = triangularAlgebraMul t' ((r a).map f) ((r b).map f)) : t = t' := by
  have k (φ ψ : Mat n B' →ₗ[B'] Mat n B') (h : ∀ a, φ ((r a).map f) = ψ ((r a).map f)) (i j) : φ (.single i j 1) = ψ (.single i j 1) := by
    let F : Mat n B →ₛₗ[f] Mat n B' := ⟨⟨(·.map f), fun _ _ => by ext; simp⟩, fun _ _ => by ext; simp⟩
    have := LinearMap.eqOn_span (f := φ.comp F) (g := ψ.comp F) (Set.forall_mem_range.2 h) (s (.single i j 1))
    rw [LinearMap.map_smulₛₗ, LinearMap.map_smulₛₗ, un.smul_left_cancel] at this
    simpa [F] using this
  let μ (t : Fin n → B') := LinearMap.mk₂ B' (triangularAlgebraMul t) (fun _ _ _ => add_orderMul ..) (fun _ _ _ => smul_orderMul ..) (fun _ _ _ => orderMul_add ..) fun _ _ _ => orderMul_smul ..
  ext j
  have e (t : Fin n → B') : triangularAlgebraMul t (.single j.castSucc j.succ 1) (.single j.succ j.castSucc 1) j.castSucc j.castSucc = t j := by
    rw [orderMul_apply, Fintype.sum_eq_single j.succ fun i ne => by simp [ne.symm], cst,
      Fintype.prod_eq_single j fun i ne => if_neg (by simp only [Fin.val_succ, Fin.val_castSucc]; omega)]
    simp
  rw [← e t, ← e t']
  have a (b) := k ((μ t).flip ((r b).map f)) ((μ t').flip ((r b).map f)) (h · b) j.castSucc j.succ
  have := k (μ t (.single j.castSucc j.succ 1)) (μ t' (.single j.castSucc j.succ 1)) a j.succ j.castSucc
  exact congrFun₂ this j.castSucc j.castSucc

def Big (z : PlainUniversalRingEmpty O D n →ₐ[O] E.Λ) : Prop := ∃ u, z u ≠ 0 ∧ ∀ y, u • y ∈ Submodule.span (PlainUniversalRingEmpty O D n) (.range fun g : D.Γ => (uP O D Empty n).r g)

theorem mat_eq {x y : Tay E (PlainUniversalRingEmpty O D n) R} (h : Big x.pt) (a : IsPlainSolution 0 D.F E.Λ S x.sol) (b : IsPlainSolution 0 D.F E.Λ S y.sol) (e : y.sol.r = x.sol.r) : y.sol.mat = x.sol.mat := by
  obtain ⟨u, ne, s⟩ := h
  have m {P : Pl D Empty n R} (s : IsPlainSolution 0 D.F E.Λ S P) (g h : D.Γ) : triangularAlgebraMul P.t (P.r g) (P.r h) = P.r (g * h) := by
    rw [s.mul _ (D.K_le_F (D.Γ_le_K g.2)) _ (D.K_le_F (D.Γ_le_K h.2)), Pl.mul, dmul_zero_exp_eq_omul, LocalAtP.star, if_pos (D.K.le (D.Γ_le_K g.2))]
  have m' := m b
  rw [e] at m'
  have t : y.sol.t = x.sol.t := t_eq s x.f.toRingHom (Lat.unit_iff_r.2 (by simpa [x.res] using ne)) fun g h => (m' g h).trans (m a g h).symm
  funext g
  rw [Sol.mat, Sol.mat, t, a.x, b.x, e]

theorem seg_one : IsSeg D 0 (2 * D.b) 0 := ⟨dvd_zero _, dvd_rfl, dvd_zero _, by omega⟩
theorem seg_left (s : IsSeg D 0 n b) : IsSeg D 0 (n + n + 1) b := ⟨s.1, s.2.trans ⟨2, by omega⟩, s.3, by have := s.4; omega⟩
theorem seg_right (s : IsSeg D 0 n b) : IsSeg D 0 (n + n + 1) (n + 1 + b) := ⟨s.1, (seg_left s).2, dvd_add s.2 s.3, by have := s.4; omega⟩

theorem eventually_forall_isSeg {ι : Type} {F : Filter ι} {Φ : ℕ → ℕ → ι → Prop} (r) (h : ∀ n b, IsSeg D 0 n b → ∀ᶠ S in F, Φ n b S) :
    ∀ᶠ S in F, ∀ n < r, ∀ b, IsSeg D 0 n b → Φ n b S :=
  (eventually_all.2 fun a : Fin r × Fin r => eventually_imp_distrib_left.2 (h a.1 a.2)).mono fun _ H n l b s => H (⟨n, l⟩, ⟨b, by have := s.4; omega⟩) s

theorem exists_tower {F : ℕ → Type*} {s : ℕ → ℕ → Prop} (le : ∀ n b, s n b → b ≤ n) {P : ∀ n, ℕ → F n → Prop}
    {Φ : ∀ n, ℕ → F n → F (n + n + 1) → F (n + n + 1) → Prop} (a₀ : ∀ n, ℕ → F n) (h₀ : ∀ n b, s n b → P n b (a₀ n b))
    (h : ∀ n b, s n b → ∀ a, P n b a → ∃ a₁ a₂, P _ b a₁ ∧ P _ (n + 1 + b) a₂ ∧ Φ n b a a₁ a₂) (r) :
    ∃ a : ∀ n, ℕ → F n, (∀ n, a (2 * n) = a₀ _) ∧ (∀ n b, s n b → P n b (a n b)) ∧ ∀ n < r, ∀ b, s n b → Φ n b (a n b) (a _ b) (a _ (n + 1 + b)) := by
  induction r with
  | zero => exact ⟨a₀, fun _ => rfl, h₀, nofun⟩
  | succ r ih =>
    obtain ⟨a, e, hP, hΦ⟩ := ih
    have : Nonempty (F (r + r + 1)) := ⟨a _ 0⟩
    choose! a₁ a₂ p₁ p₂ H using fun b k => h r b k _ (hP r b k)
    refine ⟨Function.update a (r + r + 1) fun b => if s r b then a₁ b else if r < b ∧ s r (b - (r + 1)) then a₂ (b - (r + 1)) else a _ b,
      fun n => by rw [Function.update_of_ne (by omega), e], fun n b k => ?_, fun n l b k => ?_⟩
    · obtain rfl | ne := eq_or_ne n (r + r + 1)
      · rw [Function.update_self]
        split_ifs with c d
        exacts [p₁ b c, by simpa [Nat.add_sub_cancel' d.1] using p₂ _ d.2, hP _ _ k]
      · rw [Function.update_of_ne ne]; exact hP _ _ k
    rw [Function.update_of_ne (a := n) (by omega)]
    obtain rfl | ne := eq_or_ne n r
    · simpa [k, show ¬ s n (n + 1 + b) from mt (le _ _) (by omega), show n < n + 1 + b by omega] using H b k
    · rw [Function.update_of_ne (by omega)]; exact hΦ n (by omega) b k

end ArtinAllFields.EF.Rat.JetComparison
