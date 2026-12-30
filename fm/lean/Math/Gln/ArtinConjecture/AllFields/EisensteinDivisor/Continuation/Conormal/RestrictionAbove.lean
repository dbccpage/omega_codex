import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Conormal.Defs
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Continuation.Family.Smooth
import Gln.ArtinConjecture.AllFields.EisensteinDivisor.Ladder.Filling.FlagAlgebra
noncomputable section
namespace ArtinAllFields.EisensteinContinuation₃
open ArtinSoluble ArtinSoluble.CA Gal Iwasawa IsLocalRing
variable {p : ℕ} [Fact p.Prime] {E : ImagQuad p} {F F' : Fld E} {O : Type} [CommRing O] [IsCoef p O] {Th : Theory E O}
  {S T : F.Lev} {S' : F'.Lev} {ψ : F.G → ZMod p} {n m : ℕ} {b : Frame F} {j : Fin (n + 1)}
open Fld.Lev EisensteinLadder.FlagFilling
namespace ConormalRestriction
variable {A R R' : Type} [CommRing A] [IsCNL A] [CommRing R] [CommRing R']

theorem chr_emb_eq {x : Pt O (S.Tor m) R} {i} (k : S.GlobalCharacterIdeal O i ≤ RingHom.ker x) {a c} (e : S.art a = S.art c) :
    x.chr (S.emb i a) = x.chr (S.emb i c) := by
  rw [← div_eq_one, ← map_div, ← map_div]
  exact IU_le_ker_iff.1 k _ (by rw [mem_U, map_div, e, div_self'])

theorem art_mapH_sec_eq_art_sec (h : S.HasStep S' ψ) (c) :
    S.art (S'.mapH S h.step.le (S'.sec c)) = S.art (S.sec (Cl.map (K := F.G) (L := F'.G) h.step.le h.set_eq.le c)) := by
  rw [art_mapH_eq_map_art _ _ _ h.set_eq, (BaseChange₃.hypU_of_full h.large.toFull).artin_section, (BaseChange₃.hypU_of_full h.large'.toFull).artin_section]

theorem above_map {P : GPt F n R} {x : Pt O (S.Tor (n + 1)) R} (h : P.Above x) (g : R →+* R') [IsLocalHom g] : (P.map g).Above (x.map g) := by
  refine ⟨fun j u => h.t_mem j (.of_map g _ u), ?_, fun v w a ha i => by simp [h.wild v w a ha], fun v hv w => ?_,
    fun a i u => h.diag a i (.of_map g _ (by simpa using u))⟩
  · rw [← Set.image_univ]; exact FamilyConstruction.span_map (y := fun a => (P.x a).y) (Set.image_univ ▸ h.span) g
  obtain ⟨k, u, e⟩ := h.tame v hv w
  refine ⟨k.map g, ⟨fun i l o => by simp [u.1 i l o], by simp [u.2]⟩, fun a ha => ?_⟩
  rw [show unipotentConj (P.map g).t (k.map g) ((P.map g).x a) = _ from (map_uconj P.t g k (P.x a)).symm]
  exact ⟨fun i l o => by simp [(e a ha).1 i l o], by simp [(e a ha).2]⟩

variable [IsLocalRing R]

theorem conj_flag {P : GPt F n R} (one : P.x 1 = 1) (mul : ∀ g h, P.x (g * h) = groupLaw₂ P.t (P.x g) (P.x h)) (ht : ∀ j, P.t j ∈ maximalIdeal R)
    (a : F.G) {s : Bool} {k} (hk : IsUni (!s) k) : ∃ k', IsUni (!s) k' ∧ ∀ g, (unipotentConj P.t k (P.x (a * g * a⁻¹))).y ∈ tri n R s →
      (unipotentConj P.t k' (P.x g)).y ∈ tri n R s ∧ (∀ i, (unipotentConj P.t k' (P.x g)).y i i = (unipotentConj P.t k (P.x (a * g * a⁻¹))).y i i) ∧
      ((unipotentConj P.t k (P.x (a * g * a⁻¹))).e = 0 → (unipotentConj P.t k' (P.x g)).e = 0) := by
  let ρ : F.G →* TriangularMonoid P.t := ⟨⟨P.x, one⟩, mul⟩
  obtain ⟨k', u, -, e⟩ := EisensteinLadder.FlagFilling.exists_flag ht (ρ.toHomUnits a) hk
  refine ⟨k', u, fun g t => ?_⟩
  have c : (TriangularMonoid.of P.t).symm ((ρ.toHomUnits a)⁻¹.1 * TriangularMonoid.of P.t (P.x (a * g * a⁻¹)) * ρ.toHomUnits a) = P.x g := by
    change ρ a⁻¹ * ρ (a * g * a⁻¹) * ρ a = ρ g
    rw [← map_mul, ← map_mul]; group
  have un : IsUnit (Ot.of P.t (unipotentConj P.t k (P.x (a * g * a⁻¹))).y) :=
    ((uniUnit P.t hk)⁻¹ * ρ.toHomUnits (a * g * a⁻¹) * uniUnit P.t hk).isUnit.map (groupToOrder P.t)
  have (j : Fin n) : (aft j fun i => (unipotentConj P.t k (P.x (a * g * a⁻¹))).y i i) ∣ (unipotentConj P.t k (P.x (a * g * a⁻¹))).e j :=
    (IsUnit.prod_iff.2 fun i _ => unit_diag ht un i).dvd
  choose θ hθ using this
  have := e _ _ θ ⟨t, fun _ => rfl, hθ⟩
  rw [c] at this
  exact ⟨this.tri, this.diag, (funext fun j => (this.e j).trans (hθ j).symm).trans⟩

theorem above_res (h : S.HasStep S' ψ) {P : GPt F n A} (pt : IsLocPt b S P) {f : A →+* R} {x : Pt O (S.Tor (n + 1)) R}
    (eis : S.eis O _ ≤ x.centre) (ab : (P.map f).Above x) (spans : (P.map ((residue R).comp f)).Spans) :
    ∃ P' : GPt F' n A, (∀ g, P'.mat g = P.mat (Fld.res h.step.le g)) ∧ IsFlagged S' A P' ∧ (P'.map f).Above (x.pull (S'.toTor S _ h.step.le)) := by
  have le := h.step.le
  have ex (v' : F'.Prime) : ∃ (v : F.Prime) (a : F.G), (Wild v ↔ Wild v') ∧ up v = up v' ∧ (v' ∈ S'.primes → v ∈ S.primes) ∧
      (∀ g ∈ Dec v', a * Fld.res le g * a⁻¹ ∈ Dec v) ∧
      (v' ∈ S'.primes → ∀ g : F'.G, S'.mapH S le (S'.loc v'.place g) = S.loc v.place (a * Fld.res le g * a⁻¹ : F.G)) := by
    have hm := F.mover_mem v'.place
    refine ⟨F.prime v'.place, ⟨_, hm⟩, ?_, ?_, fun k => S.prime_mem_primes.2 (h.set_eq.ge (S'.mem_primes.1 k)), fun g (hg : g.1 • v'.place = _) => ?_, fun k g => ?_⟩
    · rw [Wild, ← F.mover_smul]; exact (wildLev F).smul_mem_iff hm
    · simp only [up, ← F.mover_smul, decide_eq_decide]; exact (E.isPrimeSet_P (K := F.G) F.le).stable.smul_mem_iff hm
    · change (F.mover _ * g.1 * (F.mover _)⁻¹) • (F.prime _).place = (F.prime _).place
      rw [← F.mover_smul, mul_smul, inv_smul_smul, mul_smul, hg]
    · rw [levelNormHom_loc _ _ _ (S'.mem_primes.1 k) g.2, ← F.mover_smul]; exact (S.loc_smul hm).symm
  choose v a wild hup mem dec loc using ex
  have wm {w : F'.Prime} (hw : Wild w) : w ∈ S'.primes := S'.mem_primes.2 (wildLev_le S' hw)
  choose k uni e using fun w => conj_flag pt.one pt.mul (fun j => by simpa [GPt.coord, Frame.o] using pt.mem (.t j)) (a w) (pt.uni (v w))
  replace e := fun w hw g hg => e w _ (pt.tri _ ((wild w).2 hw) _ (dec w g hg))
  simp only [hup] at uni e
  let P' : GPt F' n A := ⟨P.t, fun g => P.x (Fld.res le g), fun w => if Wild w then k w else 1, 0⟩
  have lc {w} (hw : Wild w) (g : F'.G) : P'.loc w g = unipotentConj P.t (k w) (P.x (Fld.res le g)) := by simp [P', GPt.loc, hw]
  refine ⟨P', fun _ => rfl, ⟨pt.one, fun _ _ => pt.mul (Fld.res le _) (Fld.res le _), fun i l => (pt.cont_y i l).comp (Fld.res le).continuous,
    fun i => (pt.cont_e i).comp (Fld.res le).continuous, fun g hg => pt.unr _ (by rw [h.set_eq]; exact hg), fun w => ?_, fun w hw => if_neg hw,
    fun w hw g hg => lc hw g ▸ (e w hw g hg).1, fun w hw g hg => ?_⟩, ab.t_mem, ?_, fun w hw g hg i => ?_, fun w hm hw => ?_, fun g i => ?_⟩
  · dsimp only [P']; split_ifs; exacts [uni w, uni_one]
  · have fin : IsOfFinOrder (S.proj ⟨_, mem w (wm hw)⟩ (S'.mapH S le (S'.incl w (cl _ _ g)))) :=
      ((S.proj ⟨_, mem w (wm hw)⟩).comp ((S'.mapH S le).comp (S'.incl w))).toMonoidHom.isOfFinOrder hg.2
    rw [← loc_place, loc w (wm hw), loc_place, S.proj_incl ⟨_, mem w (wm hw)⟩] at fin
    have t := pt.tors _ ((wild w).2 hw) _ ⟨dec w g hg.1, fin⟩
    simp only [GPt.δ, lc hw]
    exact ⟨fun i => ((e w hw g hg.1).2.1 i).trans (t.1 i), (e w hw g hg.1).2.2 t.2⟩
  · rw [← Set.image_univ]
    refine FamilyConstruction.span_lift residue_surjective (top_unique ?_)
    obtain ⟨φ, _, rfl⟩ := pt.exists_hom
    refine (spans_open (z := ⟨((residue R).comp f).comp φ⟩) (I0_le_iff.2 ⟨(residue_eq_zero_iff _).2 (by simpa using eis p_mem_eis),
      funext fun j => (residue_eq_zero_iff _).2 (ab.t_mem j)⟩) spans ⟨F'.G.subgroupOf F.G, ?_⟩).ge.trans (Submodule.span_mono ?_)
    · rw [← h.step.ker_toHom]; exact (isOpen_discrete {0}).preimage (S.mem_homs_zmod.1 h.mem).2.1
    · rintro _ ⟨g, ⟨-, hg⟩, rfl⟩; exact ⟨⟨g, hg⟩, trivial, rfl⟩
  · have := ab.wild _ ((wild w).2 hw) _ (dec w g hg) i
    simp only [GPt.δ_map, Pt.chr_pull, torMap_emb, loc w (wm hw), ← this]
    rw [GPt.δ, lc hw, (e w hw g hg).2.1]; rfl
  · obtain ⟨k, u, t⟩ := ab.tame _ (mem w hm) (mt (wild w).1 hw)
    let _ := f.toAlgebra
    have fl := pt.toIsFlagged.map (.id A) le_rfl f fun _ => rfl
    obtain ⟨k', u', e⟩ := conj_flag fl.one fl.mul ab.t_mem (a w) (s := true) u
    refine ⟨k', u', fun g hg => ?_⟩
    obtain ⟨t, d⟩ := t _ (dec w g hg)
    exact ⟨(e _ t).1, fun i => ((e _ t).2.1 i).trans (by simp only [d, Pt.chr_pull, torMap_emb, loc w hm])⟩
  · refine (Ideal.Quotient.eq (I := maximalIdeal R)).1 ((Ideal.Quotient.eq.2 (ab.diag (Fld.res le g) i)).trans ?_)
    have := chr_emb_eq (x := x.map (residue R)) (i := i) (fun μ hμ => (residue_eq_zero_iff _).2 (eis (Ideal.mem_sup_right (Ideal.mem_iSup_of_mem i hμ))))
      (art_mapH_sec_eq_art_sec h (S'.toCl g))
    rw [← torMap_emb, show Cl.map (K := F.G) (L := F'.G) le h.set_eq.le (S'.toCl g) = S.toCl (Fld.res le g) from
      congrArg S.toCl (Subtype.ext (show 1 * g.1 * 1⁻¹ = g by simp))] at this
    rw [Pt.chr_pull]
    exact congrArg Units.val this.symm

end ConormalRestriction
end ArtinAllFields.EisensteinContinuation₃
