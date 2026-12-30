import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.WildCollision.Jet.Reciprocity
import Gln.ArtinConjecture.AllFields.GaloisPoints.Special
import Gln.ArtinConjecture.AllFields.GaloisPoints.WildCollision
import Gln.ArtinConjecture.AllFields.GaloisPoints.Derivations.KernelSquare
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.FlagAlgebra
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
open ArtinSoluble ArtinSoluble.CA ArtinAllFields.Gal Matrix TrivSqZeroExt Module
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F : Fld E} {S T : F.Lev} {A k : Type} [CommRing A] [IsCNL A] [Field k] [Algebra A k] {v : F.Prime}
  {n : ℕ} {b : Frame F} {z : Point (Y n b S)} {i l : Fin (n + 1)}

theorem exists_corner {P : GPt F n k} (h : IsFlagged S A P) (ht : P.t = 0) (Z : GaloisCoincidences.SpecialFibreEquations P) (adj : i.1 + 1 = l.1 ∨ l.1 + 1 = i.1) : ∃ e : F.G → k,
    (∀ g h, e (g * h) = e g + e h + (P.x g).y l i / P.χ l g * ((P.x h).y i l / P.χ l h)) ∧ IsCont A e ∧ (∀ g ∈ inertiaOff F.G S.set, e g = 0) ∧
      ∀ v, Wild v → ∀ g ∈ Tors v, (P.x g).y l i * (P.x g).y i l = 0 → e g = P.k v l i * (P.x g).y i l - (P.x g).y l i * P.k v i l := by
  have ic (i) : IsCont A fun g => (P.χ i g)⁻¹ := by simp only [← GaloisPointDerivations.χ_inv h ht]; exact (h.cont_y i i).comp continuous_inv
  wlog a : i.1 + 1 = l.1 generalizing i l
  · obtain ⟨e, e1, e2, e3, e4⟩ := this adj.symm (adj.resolve_left a)
    refine ⟨fun g => (P.x g).y l i * (P.x g).y i l * (P.χ i g)⁻¹ * (P.χ l g)⁻¹ - e g, fun g g' => ?_,
      ((((h.cont_y l i).mul (h.cont_y i l)).mul (ic i)).mul (ic l)).sub e2, fun g m => by simp [e3 g m, h.unr g m, show i ≠ l by omega], fun v w g m z => ?_⟩
    · simp only [e1, Z.mul, h.mul, groupMul_y_eq_algebraMul, ht, GaloisPointDerivations.triangularAlgebraMul_zero_of_adjacent _ _ adj, GaloisPointDerivations.triangularAlgebraMul_zero_of_adjacent _ _ adj.symm, ← GPt.χ.eq_1]
      field_simp [Z.ne]; ring
    · simp only [z, e4 v w g m (by rwa [mul_comm])]; ring
  obtain ⟨j, rfl, rfl⟩ : ∃ j : Fin n, j.castSucc = i ∧ j.succ = l := ⟨⟨i, by omega⟩, rfl, Fin.ext a⟩
  refine ⟨fun g => (P.x g).e j * ∏ m : Fin (n + 1) with j.1 < m.1, (P.χ m g)⁻¹, fun g g' => ?_, (h.cont_e j).mul (.prod _ fun m _ => ic m),
    fun g m => by simp [h.unr g m], fun v w g m _ => ?_⟩
  · have s (f : Fin (n + 1) → k) : ∏ m with j.1 < m.1, f m = f j.succ * ∏ m with j.1 + 1 < m.1, f m := by
      rw [← Finset.prod_insert (by simp)]; congr 1; ext; simp [Fin.ext_iff]; omega
    have n0 (g) : ∏ m with j.1 + 1 < m.1, P.χ m g ≠ 0 := Finset.prod_ne_zero_iff.2 fun _ _ => Z.ne _ _
    simp only [Z.mul, h.mul, groupLaw₂, ht, minor_zero, defect_zero, s, Finset.prod_inv_distrib, Finset.prod_mul_distrib, ← GPt.χ.eq_1, Pi.zero_apply]
    field_simp [Z.ne, n0 g, n0 g']; ring
  obtain ⟨d, e⟩ := h.tors v w g m
  have d' (i) : (P.x g).y i i = 1 := (Z.δ v i g).symm.trans (d i)
  have := congr($((ArtinAllFields.EisensteinLadder.FlagFilling.uconj_eq_iff (h.uni v)).1 (show unipotentConj P.t (P.k v) (P.x g) = P.loc v g from rfl)).e j)
  simp only [GPt.δ] at d
  simp [groupLaw₂, ht, minor_zero, defect_zero, (h.uni v).2, d, d', e] at this
  simp only [GPt.χ, d', _root_.inv_one, Finset.prod_const_one]
  by_cases o : Out (up v) j.castSucc j.succ
  · rw [(h.uni v).1 j.succ j.castSucc (by revert o; cases up v <;> simp [Out])] at this ⊢; linear_combination this
  · rw [Z.loc _ _ _ _ o] at this; linear_combination this

theorem exists_coll [CharP z.k p] {α : Root F n} (cl : RootClean b S α) (hz : z.ker = (upt n b S).rootIdeal α ⊔ I0 n b S) :
    ∃ X : Dat F z.k, X.v = α.v ∧ ⇑X.ℓ = z.pt.ratio α.k α.i ∧ Coll S (Y n b S) X := by
  obtain ⟨h0, dim, sp, -, ind⟩ := GenericPointOpenness.root_facts cl.clean hz
  obtain ⟨gr, spec⟩ := cl.special z hz
  have G : GaloisCoincidences.IsGen z α := ⟨h0, hz ▸ le_sup_left, by omega⟩
  have ok := cl.clean.toOk
  have h := z.isPt.toIsFlagged
  have ht := (I0_le_iff.1 h0).2
  have Z := GaloisCoincidences.specialFibreEquations_pt h0
  have ne := GaloisCoincidences.root_ne α
  obtain ⟨e, e1, e2, e3, e4⟩ := exists_corner h ht Z (GaloisCoincidences.root_adj α)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : F.G →* z.k, ⇑ℓ = z.pt.ratio α.k α.i := ⟨⟨⟨_, Z.ratio_one⟩, Z.ratio_mul _ _⟩, rfl⟩
  have inv (g) : (z.pt.ratio α.k α.i g)⁻¹ = z.pt.ratio α.i α.k g := by simp [GPt.ratio, GaloisPointDerivations.χ_inv h ht]
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := entry_mem_arrows h0 (GaloisCoincidences.root_adj α).symm
  obtain ⟨c1, c2, c3, -, c5, c6⟩ := entry_mem_arrows h0 (GaloisCoincidences.root_adj α)
  obtain ⟨a1, a2, a3, a4, -⟩ := cobd_mem_arrows h0 α.k α.i
  rw [show decide (α.k < α.i) = !decide (α.i < α.k) by rw [← decide_not, decide_eq_decide]; omega] at c5 c6
  simp only [← GaloisCoincidences.root_up, Bool.eq_not, neg_eq_zero] at b5 b6 c5 c6 a4
  have triv (g) (m : g ∈ Dec α.v) : z.pt.ratio α.k α.i g = 1 := Z.ratio_eq.2 (GaloisCoincidences.root_χ h0 G.root m).symm
  have tor {w} (a : Wild w) {g} (m : g ∈ Tors w) (i l) : z.pt.ratio i l g = 1 ∧ z.pt.entry i l g = (z.pt.x g).y i l := by
    simp [GPt.ratio, GPt.entry, GaloisPointDerivations.χ_inv h ht, ← Z.δ w _ g, (h.tors w a g m).1]
  have nc (w) (m : w ∈ S.primes) (n : w ≠ α.v) : ∃ g ∈ Dec w, F.ε g = 1 ∧ z.pt.ratio α.k α.i g ≠ 1 := by
    simpa [ne.symm, Z.δ, Z.ratio_eq] using spec.apart w m (by simpa) {α.k} {α.i}
  have nb (x m) (H : ∀ g, F.ε g = 1 → x * z.pt.entry α.k α.i g = z.pt.ratio α.k α.i g * m - m) : x = 0 ∧ m = 0 := by
    have : x • entryLinearMap z.k z.k α.k α.i = m • (entryLinearMap z.k z.k α.k α.k - entryLinearMap z.k z.k α.i α.i) := LinearMap.ext_on sp <| by
      rintro _ ⟨g, e, rfl⟩
      have := H g e
      simp only [GPt.ratio, GPt.entry, GaloisPointDerivations.χ_inv h ht] at this
      field_simp [Z.ne] at this
      simpa [GPt.χ] using this
    exact ⟨by simpa [ne, ne.symm] using congr($this (single α.k α.i 1)), by simpa [ne, ne.symm] using congr($this (single α.k α.k 1)).symm⟩
  refine ⟨⟨α.v, ℓ, z.pt.entry α.k α.i, z.pt.entry α.i α.k, e, fun w => -z.pt.k w α.k α.i, fun w => -z.pt.k w α.i α.k⟩, rfl, hℓ, ?_⟩
  constructor <;> try simp only [hℓ, inv]
  · exact (isLocPt_universalPoint n b S).p_mem
  · exact ok.base.f1
  · exact ok.full
  · exact ok.deep
  · exact α.wild
  · simpa using a2.add (.const 1)
  · exact fun g m => sub_eq_zero.1 (a3 g m)
  · obtain ⟨w, a, m⟩ := GenericPointOpenness.exists_wild spec.card
    obtain ⟨g, -, e, n1⟩ := nc w (a.mem S) (by simpa using m)
    refine ⟨g, e, fun o => ?_⟩
    obtain ⟨j, r, nd, e⟩ := Nat.exists_eq_pow_mul_and_not_dvd o.orderOf_pos.ne' p (Nat.Prime.ne_one Fact.out)
    have r1 (i g) : IsLocalRing.residue _ ((upt n b S).χ i g) = 1 :=
      Ideal.Quotient.eq.2 (by simpa [GPt.coord, Frame.o, GPt.χ] using (isLocPt_universalPoint n b S).mem (.y g i i))
    have : CharP (IsLocalRing.ResidueField (Y n b S)) p :=
      (CharP.charP_iff_prime_eq_zero Fact.out).2 ((IsLocalRing.residue_eq_zero_iff _).2 (isLocPt_universalPoint n b S).p_mem)
    have u := (((IsLocalRing.residue_ne_zero_iff_isUnit (∑ i ∈ .range r, (upt n b S).ratio α.k α.i g ^ i)).1
      (by simpa [GPt.ratio, r1, CharP.cast_eq_zero_iff _ p])).map z.f).ne_zero
    simp only [map_sum, map_pow, ← GaloisCoincidences.ratio_map] at u
    exact mul_ne_zero u (sub_ne_zero.2 n1) ((geom_sum_mul (z.pt.ratio α.k α.i g) r).trans
      (sub_eq_zero.2 ((ExpChar.pow_prime_pow_mul_eq_one_iff p j r _).1 (e ▸ pow_orderOf_eq_one _))))
  · exact triv
  · exact fun w m n => (nc w m n).imp fun _ h => ⟨h.1, h.2.2⟩
  · exact ⟨b1, b2, b3⟩
  · exact ⟨c1, c2, c3⟩
  · refine fun w a u => ⟨fun g m => by rw [b5 w ⟨a, u⟩ g m]; ring, fun g m => ?_⟩
    have := b5 w ⟨a, u⟩ g m.1
    simp [tor a m] at this
    simp [e4 w a g m (by simp [this]), this, tor a m]
  · refine fun w a u => ⟨fun g m => by rw [c5 w ⟨a, u⟩ g m]; ring, fun g m => ?_⟩
    have := c5 w ⟨a, u⟩ g m.1
    simp [tor a m] at this
    simp [e4 w a g m (by simp [this]), this, tor a m, mul_comm]
  · intro g g'; simp only [e1, GPt.ratio, GPt.entry, GaloisPointDerivations.χ_inv h ht]; field_simp [Z.ne]
  · exact e2
  · exact e3
  · exact nb
  · exact fun g m => (tor α.wild m _ _).2.trans ((Z.loc _ _ _ _ (GaloisCoincidences.root_not_out α)).symm.trans (((GaloisCoincidences.root_le_iff z.f).1 G.root).2 g m))
  · obtain ⟨-, -, -, x, hx, e, ne⟩ := (G.free cl.clean).root ok α G.root (by omega)
    exact ⟨x, hx, e, mul_ne_zero (by rwa [Z.loc _ _ _ _ (GaloisCoincidences.root_not_out α)] at ne) (Z.ne _ _)⟩
  intro ξ hξ β t a hβ s1 s2
  obtain ⟨V, hV, _, le⟩ : ∃ V, V = z.arrowsWith α.k α.i (Function.update (fun _ g => z.pt.ratio α.k α.i g - 1) α.v ξ) ∧
      FiniteDimensional z.k V ∧ finrank z.k V ≤ 2 := by
    rw [cst_eq] at hξ
    obtain rfl | rfl := hξ
    · exact ⟨_, rfl, GaloisCoincidences.finite h0 (GaloisCoincidences.upd α ⟨fun _ _ => sigma F _, fun _ f _ _ => (_root_.map_natCast f _).symm⟩) _ _, gr.sigma⟩
    · exact ⟨_, rfl, GaloisCoincidences.finite h0 (GaloisCoincidences.upd α ⟨fun P _ => P.entry α.i α.k, fun P f _ => GaloisCoincidences.entry_map P f _ _⟩) _ _, gr.hilbert⟩
  have K {β} (hβ : Coc S (Y n b S) (z.pt.ratio α.k α.i) β) (t : F.Prime → z.k) (a) (s1 : ∀ w, Wild w → up w = up α.v → w ≠ α.v → Spl (z.pt.ratio α.k α.i) β w (t w))
      (s2 : ∀ g ∈ Dec α.v, β g = ξ g * a) : ∃ x : V, x.1.1 = β ∧ x.1.2 α.v = a := by
    refine ⟨⟨(β, fun w => if Wild w ∧ up w = decide (α.i < α.k) then Function.update t α.v a w else 0),
      hV.ge ⟨hβ.mul, hβ.cont, hβ.unr, fun w d => ?_, fun w u g m => ?_, fun _ h => if_neg h⟩⟩, rfl, by simp [α.wild, ← GaloisCoincidences.root_up]⟩
    · by_cases m : w.place ∈ S
      · obtain ⟨g, a, -, n⟩ := nc w (S.mem_primes.2 m) fun e => d.not_wild (e ▸ α.wild)
        obtain ⟨s, hs⟩ := hβ.deep d a (sub_ne_zero.2 n).isUnit
        simp only [hs _ (frob_mem w), hs _ (tau_mem d.not_wild)]; linear_combination s * a4 w d
      · rw [GaloisCoincidences.slope_zero (z.isPt.η_zero w fun h => m h.2), zero_mul]
        exact hβ.unr _ ⟨_, m, (isTau_tau d.not_wild).1.1.1⟩
    · simp only [if_pos u]
      obtain rfl | n := eq_or_ne w α.v
      · simpa using s2 g m
      · simpa [n, sub_mul] using s1 w u.1 (u.2.trans (GaloisCoincidences.root_up α).symm) n g m
  obtain ⟨y, rfl, rfl⟩ := K hβ t a s1 s2
  obtain ⟨u, u1, u2⟩ := K ⟨b1, b2, b3⟩ _ 0 (fun w a u _ g m => (b5 w ⟨a, u⟩ g m).trans (sub_one_mul _ _)) fun g m => by simp [b5 _ ⟨α.wild, rfl⟩ g m, triv g m]
  obtain ⟨v, v1, v2⟩ := K ⟨a1, a2, a3⟩ 1 0 (by simp [Spl]) fun g m => by simp [triv g m]
  have li : LinearIndependent z.k ![u, v] := LinearIndependent.pair_iff.2 fun x m e => (nb x (-m) fun g _ => by
    have := congr(($e).1.1 g)
    simp [u1, v1] at this
    linear_combination this).imp_right neg_eq_zero.1
  obtain ⟨c, rfl⟩ := (Submodule.top_le_span_range_iff_forall_exists_fun z.k).1 (li.span_eq_top_of_card_eq_finrank (li.fintype_card_le_finrank.antisymm le)).ge y
  exact ⟨by simp [u2, v2], c 0, c 1, fun g => by simp [u1, v1]; ring⟩

end ArtinAllFields.EisensteinContinuation₃.WildCollision.CharacterJet
