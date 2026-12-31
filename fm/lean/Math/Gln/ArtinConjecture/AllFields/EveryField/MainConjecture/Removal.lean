import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Embedding.Reduction
import Gln.ForMathlib.Compatibility.MemLp
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.InitialPoints.BaseField
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.TowerDefs
import Gln.ArtinConjecture.AllFields.EveryField.MainConjecture.Embedding
noncomputable section 
namespace ArtinAllFields.EF.MC
open ArtinSoluble ArtinSoluble.L ArtinSoluble.CA IsLocalRing Iwasawa PowerSeries Filter
open Gal
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {K F : Fld E} {n e : ℕ} {R : Type} [CommRing R] [IsCNL R] [Algebra ℤ_[p] R] {P : Rep p n R}
  {𝔞 : Ideal R} {Q S X : K.Lev} {keep : 𝔾 p} {A N N' : Set (Place p)}

omit [Algebra ℤ_[p] R] in
theorem IsRep.rep_apply (h : IsRep E K.G N P) (g) : P.rep K g = toMat P.t (P.x g) := by
  have k : ∃ φ : K.G →* Gal.Mat n R, ⇑φ = fun g : K.G => toMat P.t (P.x g) :=
    ⟨⟨⟨fun g => toMat P.t (P.x g), by simp [CentralEmbeddingProblem.x_one h]⟩, fun a b => by simp [h.mul a a.2 b b.2, toMat_orderMul]⟩, rfl⟩
  rw [Rep.rep, asHom, dif_pos k, k.choose_spec]
omit [Algebra ℤ_[p] R] in
theorem IsRep.small [PComplete p R] (h : IsRep E K.G S.set P) (ne : (tames S).Nonempty) : Small S (P.rep K) := by
  refine ⟨⟨PComplete.mem_maximalIdeal p R, fun i k => ?_, fun g ⟨w, a, b⟩ => ?_⟩, fun g i k => ?_, ne⟩ <;> simp only [h.rep_apply]
  · exact (IsCont.const _).mul (h.cont i k)
  · rw [h.unr w a g ⟨b, g.2⟩, toMat_one]
  · rw [← toMat_one P.t, Matrix.sub_apply, toMat_apply, toMat_apply, ← mul_sub]; exact Ideal.mul_mem_left _ _ (h.x_mem g g.2 i k)
omit [Algebra ℤ_[p] R] in
theorem IsRep.mono {k L : LimitField p} (h : IsRep E k N P) (l : L ≤ k) (m : N ⊆ N') : IsRep E L N' P := 
  ⟨h.t_mem, fun g a => h.x_mem g (l a), h.j_mem, fun g a x b => h.mul g (l a) x (l b), fun i k => (h.cont i k).comp (continuous_inclusion l),
    fun w a g b => h.unr w (mt (m ·) a) g ⟨b.1, l b.2⟩, fun w a g b => h.flag w a g (l b), fun w a g b t => h.tors w a g ⟨b.1, l b.2⟩ (by
      rw [← Cl.map_cl (inf_le_inf_left w.D l) subset_rfl b]; exact MonoidHom.isOfFinOrder (ContinuousMonoidHom.toMonoidHom _) t)⟩
omit [Algebra ℤ_[p] R] in
theorem IsRep.map {k} (h : IsRep E k N P) {R' : Type} [CommRing R'] [IsCNL R'] (f : R →+* R') [IsLocalHom f] : IsRep E k N (P.map f) := by
  have one {y : Gal.Mat n R} (a : ∀ i k, (y - 1) i k ∈ maximalIdeal R) (i k) : (y.map f - 1) i k ∈ maximalIdeal R' := by
    rw [← Matrix.map_one f f.map_zero f.map_one, ← Matrix.map_sub f f.map_sub]; exact map_nonunit f _ (a i k)
  refine ⟨fun j => map_nonunit f _ (h.t_mem j), fun g a => one (h.x_mem g a), fun w a => one (h.j_mem w a), fun g a x b => by simp [Rep.map, h.mul g a x b, map_orderMul],
    fun i k => (h.cont i k).localHom f, fun w a g b => by simp [h.unr w a g b], fun w a g b => ?_, fun w a g b t i => by simp [h.tors w a g b t]⟩
  obtain ⟨b, b1, b2, b3⟩ := h.flag w a g b
  exact ⟨b.map f, fun i k o => by simp [b1 i k o], by simp only [Rep.map, ← map_orderMul, b2], fun m i => congrArg f (b3 m i)⟩
theorem IsInGaloisPExtension.trans {F'} (h : IsInGaloisPExtension K F) (k : IsInGaloisPExtension F F') : IsInGaloisPExtension K F' := 
  let ⟨a, ha⟩ := h.pow; let ⟨b, hb⟩ := k.pow
  ⟨k.le.trans h.le, k.fixed, a + b, fun g m => by rw [pow_add, pow_mul]; exact hb _ (ha g m)⟩
theorem Meets.pExt {ψ₀ ψ} (h : Meets Q S ψ₀ F ψ) (hK : IsFixedField K.G) : IsInGaloisPExtension K F := 
  let ⟨T, hT, m⟩ := h.level
  ⟨h.le, isFixedField_of_unramOutside hK T.isLevel.1 hT.fixed fun w hw g hg => (h.ker ⟨g, hg.2⟩).2 (CentralEmbeddingProblem.homs_unr m ⟨w, hw, hg.1⟩), 1,
    fun g hg => (h.ker (⟨g, hg⟩ ^ p ^ 1)).2 (by rw [CentralEmbeddingProblem.homs_pow m]; simp)⟩
theorem Meets.onto {ψ₀ ψ} (h : Meets Q S ψ₀ F ψ) (g : K.G) : ∃ u ∈ inertiaOff K.G S.set, (g * u).1 ∈ F.G := 
  let ⟨_, _, m⟩ := h.level; let ⟨j, ⟨w, a, b⟩, ne⟩ := h.new
  ⟨j ^ (-ψ g / ψ j).val, ⟨w, a, pow_mem b _⟩, (h.ker _).2 (by simp [m.1, CentralEmbeddingProblem.homs_pow m, ne])⟩
theorem Purges.bind {Φ Ψ} (h : Purges keep N Φ K) (hK : IsFixedField K.G) (m : N ⊆ N') (k : ∀ F, IsInGaloisPExtension K F → Φ F → Purges keep N' Ψ F) :
    Purges keep N' Ψ K := by
  induction h with
  | done h => exact k _ ⟨le_rfl, hK, 0, fun _ h => pow_mem h _⟩ h
  | step T Z ψ₀ a b c d _ ih => exact .step T Z ψ₀ a (b.trans m) c d fun F ψ h => ih F ψ h (h.pExt hK).fixed fun L l => k L ((h.pExt hK).trans l)
theorem Thin.f1 (h : Thin P 𝔞 K) : K.F1 := fun w hw => (h w hw).imp fun _ h => ⟨h.1, h.2.1⟩
theorem Thin.split (h : Thin P 𝔞 K) (l : F ≤ K) (s : ∀ w ∈ pPlaces p, w.Split K.G F.G) : Thin P 𝔞 F := fun w hw =>
  let ⟨g, a, b, c⟩ := h w hw; ⟨⟨g, s w hw ⟨a, g.2⟩⟩, a, CentralEmbeddingProblem.σ_ne_zero l _ b, c⟩
theorem IsTuple.res (h : IsTuple Q P) (l : F ≤ K) {T : F.Lev} (r : IsRep E F.G T.set P) (fx : IsFixedField F.G) (f : F.F1) (hT : ∀ w ∈ T, w.IsFixed) : IsTuple T P :=
  ⟨r, h.finite, h.flat, fx, f, hT, h.t_dvd, h.alg.imp fun _ h w g m => h w g ⟨m.1, l m.2⟩,
    fun L => (h.spans (F.K ⊓ L)).imp fun _ h y => Submodule.span_mono (Set.image_mono (by exact fun _ m => ⟨m.1.2, m.2⟩)) (h y)⟩
theorem IsTuple.clean (h : IsTuple Q P) (l : F ≤ K) (c : Clean P 𝔞 A F) : IsTuple (wildLev F) P := h.res l c.isRep c.fixed c.base.f1 fun _ h => ⟨p, h⟩
theorem IsTuple.split (h : IsTuple Q P) (thin : Thin P 𝔞 K) (l : IsInGaloisPExtension K F) (s : ∀ w ∈ pPlaces p, w.Split K.G F.G) :
    IsTuple (Q.above l.le) P ∧ Thin P 𝔞 F := 
  ⟨h.res l.le (h.toIsRep.mono l.le subset_rfl) l.fixed (thin.split l.le s).f1 h.fixed, thin.split l.le s⟩
theorem Clean.split (c : Clean P 𝔞 A K) (l : IsInGaloisPExtension K F) (s : ∀ w ∈ pPlaces p, w.Split K.G F.G) : Clean P 𝔞 A F := 
  ⟨l.fixed, CentralEmbeddingProblem.isBase_of_le c.base l.le (fun w hw => let ⟨g, a, b⟩ := c.base.f1 w hw; ⟨⟨g, s w hw ⟨a, g.2⟩⟩, a, CentralEmbeddingProblem.σ_ne_zero l.le _ b⟩) s,
    c.isRep.mono l.le subset_rfl, fun w hw g h => c.dies w hw g ⟨h.1, l.le h.2⟩⟩

theorem CentralEmbeddingProblem.purges_split (r : IsRep E K.G (pPlaces p) P) (thin : Thin P 𝔞 K) (dies : ∀ w ∈ pPlaces p, ∀ g ∈ w.D ⊓ K.G, P.IsOneMod 𝔞 g)
    (big : ∀ w ∈ pPlaces p, 100 * (n + 1) ^ 4 ≤ w.locDeg K.G) (k : ℕ) (l : F ≤ K) (fx : IsFixedField F.G) (s : ∀ w ∈ pPlaces p, w.Split K.G F.G)
    (ix : 25 ≤ F.G.relIndex K.G + k) : Purges keep N (fun F => ∃ A, Clean P 𝔞 A F) F := by
  induction k generalizing F with
  | zero => exact .done ((EisensteinLadder.Sds.exists_isBase l (thin.split l s).f1 s ix big).imp fun A h => ⟨fx, h, r.mono l subset_rfl, fun w hw g h => dies w hw g ⟨h.1, l h.2⟩⟩)
  | succ k ih =>
  refine .step (wildLev F) _ 0 ⟨le_rfl, fun _ h => ⟨p, h⟩⟩ (fun _ h => (h.2 h.1).elim) (zero_mem _) (fun _ => rfl) fun L ψ m =>
    ih (m.le.trans l) (m.pExt fx).fixed (fun w hw g hg => (m.ker ⟨g, s w hw hg⟩).2 (m.wild w hw _ hg.1)) ?_
  obtain ⟨g, -, ne⟩ := m.new
  have : F.G.relIndex K.G < L.G.relIndex K.G := Subgroup.index_strictAnti (SetLike.lt_iff_le_and_exists.2 ⟨fun _ h => m.le h, ⟨g, l g.2⟩, g.2, mt (m.ker g).1 ne⟩)
  omega

theorem CentralEmbeddingProblem.purges (pm : (p : R) ∈ maximalIdeal R) (op : maximalIdeal R ^ e ≤ 𝔞) (hk : ∃ w ∈ pPlaces p, keep ∈ w.D) (dies : P.IsOneMod 𝔞 keep) (k : ℕ)
    (r : IsRep E K.G Q.set P) (fx : IsFixedField K.G) (hQ : ∀ w ∈ Q, w.IsFixed) (thin : Thin P 𝔞 K) (tame : ∀ w ∉ pPlaces p, ∀ g ∈ w.I ⊓ K.G, P.x (g ^ p ^ k) = 1)
    (wild : ∀ w ∈ pPlaces p, 100 * (n + 1) ^ 4 ≤ w.locDeg K.G + k ∧
      ((fun g => Ot.of (Ideal.Quotient.mk 𝔞 ∘ P.t) ((P.x g).map (Ideal.Quotient.mk 𝔞))) '' (w.D ⊓ K.G : Subgroup _)).encard ≤ k + 1) :
    Purges keep Q.set (fun F => ∃ A, Clean P 𝔞 A F) K := by
  induction k generalizing K with
  | zero =>
    refine purges_split { r with unr := by simpa only [pow_zero, pow_one] using tame } thin (fun w hw g hg => ?_) (fun w hw => (wild w hw).1) 25 le_rfl fx (fun _ _ => inf_le_right) le_add_self
    exact (red_eq_one r (g := ⟨g, hg.2⟩)).1 ((Set.encard_le_one_iff.1 (wild w hw).2 _ _ ⟨g, hg, rfl⟩ ⟨1, one_mem _, rfl⟩).trans (red r 𝔞).map_one)
  | succ k ih =>
  obtain ⟨c, c1, c2, c3⟩ : ∃ c, red r 𝔞 c = 1 ∧ (∃ w ∈ pPlaces p, ↑c ∈ w.D) ∧ ∀ h, ⟨keep, h⟩ = c := by
    by_cases h : keep ∈ K.G
    exacts [⟨⟨keep, h⟩, (red_eq_one r).2 dies, hk, fun _ => rfl⟩, ⟨1, map_one _, ⟨_, E.v_mem, one_mem _⟩, fun m => (h m).elim⟩]
  obtain ⟨T, hT, ψ₀, h0, z, nm⟩ := exists_wildPlaceClass fx _ (red_const r op) (fun g => ⟨e, (red_eq_one r).2 fun i k => op (dies_maximalIdeal_pow_pow_prime_pow r pm g.2 e i k)⟩)
    (by simp only [red_eq_one]; exact thin) c c1 c2
  refine .step Q (Q ⊔ T) ψ₀ ⟨le_sup_left, fun w h => Or.elim h (hQ w) (hT.fixed w)⟩ (fun _ h => h.1) (T.homs_mono le_sup_right h0) (fun h => by rwa [c3]) fun L ψ m => ?_
  have ker {w} (hw : w ∈ pPlaces p) (g : K.G) (h : ↑g ∈ w.D) : ↑g ∈ L.G ↔ ψ₀ g = 0 := by rw [m.ker, m.wild w hw g h]
  refine ih (Q := Q.above m.le) (r.mono m.le subset_rfl) (m.pExt fx).fixed hQ (fun w hw => ?_) (fun w hw g hg => ?_) fun w hw => ?_
  · obtain ⟨g, a, b, c, d⟩ := (nm w hw).1
    exact ⟨⟨g, (ker hw g a).2 d⟩, a, σ_ne_zero m.le _ b, (red_eq_one r).1 c⟩
  · by_cases q : w ∈ Q; swap; · exact r.unr w q _ (pow_mem (Subgroup.mem_inf.2 ⟨hg.1, m.le hg.2⟩) _)
    obtain ⟨V, hV, hψ⟩ := m.level
    have le := le_sup_left.trans hV.le
    exact eq_one_of_forall_dies_pow fun i => (red_eq_one r).1 (tame_step fx hV.fixed _ (red_const r le_rfl) (fun g h => let ⟨w, a, b⟩ := off le h; red_of_one r (r.unr w a g ⟨b, g.2⟩))
      ⟨le q, hw⟩ hψ (m.ram w ⟨q, hw⟩) (e := k) (fun g h => red_of_one r (tame w hw g ⟨h, g.2⟩)) ⟨g, m.le hg.2⟩ hg.1 ((m.ker _).1 hg.2))
  obtain ⟨-, ⟨g, hg, ne⟩, alt⟩ := nm w hw
  have : w.locDeg K.G < w.locDeg L.G := Subgroup.index_strictAnti (SetLike.lt_iff_le_and_exists.2 ⟨fun _ h => m.le h, ⟨g, hg⟩, g.2, mt (ker hw g hg).1 ne⟩)
  obtain ⟨deg, card⟩ := wild w hw
  refine ⟨by omega, ?_⟩
  obtain h | h := alt
  · exact (Set.encard_mono (Set.forall_mem_image.2 fun g a => h ⟨g, m.le a.2⟩ a.1)).trans ((Set.encard_singleton 1).trans_le le_add_self)
  refine (ENat.add_le_add_iff_right ENat.one_ne_top).1 ((Set.encard_insert_of_notMem (a := red r 𝔞 g) ?_).ge.trans (le_trans (Set.encard_mono ?_) card)); swap
  · exact Set.insert_subset ⟨g, ⟨hg, g.2⟩, rfl⟩ (Set.image_mono fun _ a => ⟨a.1, m.le a.2⟩)
  rintro ⟨x, ⟨x1, x2⟩, eq⟩
  lift x to K.G using m.le x2
  rw [← mul_inv_cancel_left x g, h0.1, (ker hw x x1).1 x2, zero_add] at ne
  exact ne (h _ (mul_mem (inv_mem x1) hg) ((red r 𝔞).eq_iff.1 eq.symm))

theorem IsTuple.purges_clean (h : IsTuple Q P) (op : maximalIdeal R ^ e ≤ 𝔞) (thin : Thin P 𝔞 K) (hk : ∃ w ∈ pPlaces p, keep ∈ w.D)
    (dies : P.IsOneMod 𝔞 keep) : Purges keep Q.set (fun F => ∃ A, Clean P 𝔞 A F) K := by
  have pm : (p : R) ∈ maximalIdeal R := by
    have := h.finite
    rw [← map_natCast (algebraMap ℤ_[p] R), ← Ideal.mem_comap, eq_maximalIdeal (CompatibilityTheory.Ideal.isMaximal_comap_of_isIntegral_of_isMaximal (R := ℤ_[p]) (maximalIdeal R))]
    exact PadicInt.p_nonunit
  obtain ⟨a, ha⟩ := h.alg
  obtain ⟨b, hb⟩ := (CentralEmbeddingProblem.red_const h.toIsRep op).range_finite.exists_encard_eq_coe
  refine CentralEmbeddingProblem.purges pm op hk dies (b + 100 * (n + 1) ^ 4 + a) h.toIsRep h.field h.fixed thin (fun w hw g hg => ?_) fun w _ => ⟨by omega, ?_⟩
  · rw [pow_add, pow_mul]; exact (ha w _ (pow_mem hg _)).1 hw
  · refine (Set.encard_mono ?_).trans (hb.trans_le (by norm_cast; omega))
    exact Set.forall_mem_image.2 fun g hg => ⟨⟨g, hg.2⟩, rfl⟩

end ArtinAllFields.EF.MC
