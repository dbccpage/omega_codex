import Gln.Functoriality.SmallRank.LFunctions.ClassConverseTheorem.SegmentMultiplicativity
import Gln.Functoriality.SmallRank.AutomorphicForms.CyclicBaseChange.BoundedExponents
section
open NumberField Filter Matrix
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace Quo IsSubquotientRep)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass ClassEmbedsInProduct ClassSubquotientOfProduct IsQuotientOfProduct₂ Dat)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (qs IsUnlinkedSegmentProduct InverseLocalLPolynomial LpM ψv)
variable {x : Pt}

theorem norm_nu (z : ℂ) (u : x.Kˣ) : ‖(nu x z u : ℂ)‖ = ‖(u : x.K)‖ ^ z.re := by
  have c := BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont (x := x) z)
  have := BaseChangeAndInduction.Bx.exponent_support_unramifiedChar (x := x) (z := z) (c := ch (nu x z)) (by rw [LocalHarmonicAnalysis.LinkedSegments.Cu.supp c]; exact Multiset.mem_singleton_self _) u
  rwa [BaseChangeAndInduction.centralChar_charClass (BaseChangeAndInduction.nu_cont z), BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont z), Nat.cast_one, one_mul] at this

theorem ex_tw {c : Cl x} (h : 0 < dm c) {t : ℝ} (e : AutomorphicTensorProduct.Ex c t) (w : ℂ) : AutomorphicTensorProduct.Ex (tw (nu x w) c) (t + w.re) := fun u => by
  have u0 : 0 < ‖(u : x.K)‖ := norm_pos_iff.2 u.ne_zero
  rw [BaseChangeAndInduction.cc_tw (BaseChangeAndInduction.nu_cont w) h, BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont w), MonoidHom.mul_apply, MonoidHom.pow_apply, Units.val_mul, Units.val_pow_eq_pow_val, norm_mul, norm_pow,
    norm_nu, e u, ← Real.rpow_natCast, ← Real.rpow_mul u0.le, ← Real.rpow_add u0]
  ring_nf

theorem exponent_twist_nu {c : Cl x} (h : LocalHarmonicAnalysis.LinkedSegments.Cu c) (w : ℂ) : nx (tw (nu x w) c) = nx c + w.re := by
  obtain ⟨t, e⟩ := BaseChangeAndInduction.Bx.exists_exponent_of_cuspidal h
  rw [AutomorphicTensorProduct.Ex.nx (by rw [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont w)]; exact h.pos) (ex_tw h.pos e w), AutomorphicTensorProduct.Ex.nx h.pos e]

theorem exists_segments_twisted_localComponent (Gl : BaseChangeAndInduction.Glob) (E : BaseChangeAndInduction.LocalExponentBounds) {k : CharactersWithLocalConditions.Fld} [NumberField k] {n : ℕ} (π : Cusp k (Fin n))
    (hn : 0 < n) (hu : π.Unitary) (v : AutomorphicTensorProduct.Pl k) (w : ℂ) :
    ∃ M : Multiset (Cl (ptV k v) × ℕ), IsUnlinkedSegmentProduct (tw (nu _ w) (AutomorphicTensorProduct.localComponentClass π v)) M ∧
      ∀ p ∈ M, LocalHarmonicAnalysis.LinkedSegments.Cu p.1 ∧ |nx p.1 - w.re| < 1 / 2 ∧ p.2 + 1 ≤ n := by
  obtain ⟨g, -, G, d, gp, -⟩ := Gl k n π v hn
  obtain ⟨M0, hs, sm⟩ := AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global Gl E k (AutomorphicTensorProduct.cf π hn) v hu
  have h0 : 0 < dm (AutomorphicTensorProduct.localComponentClass π v) := by rw [d]; exact hn
  refine ⟨M0.map fun p => (tw (nu _ w) p.1, p.2), hs.tw h0 (BaseChangeAndInduction.nu_cont w), fun p hp => ?_⟩
  obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.1 hp
  obtain ⟨c, t, et, lt⟩ := sm q hq
  refine ⟨c.tw (BaseChangeAndInduction.nu_cont w), ?_, ?_⟩
  · rw [exponent_twist_nu c, AutomorphicTensorProduct.Ex.nx c.pos et]; simpa using lt
  · have e1 : dm (AutomorphicTensorProduct.localComponentClass π v) = (M0.map fun p => dm (qs p)).sum := rank_eq_sum_of_unlinkedSegmentProduct hs
    have e2 : q.2 + 1 ≤ dm (qs q) := by
      rw [← BaseChangeAndInduction.rk_supp (AutomorphicTensorProduct.dm_qs_pos c), AutomorphicTensorProduct.supp_qs_eq_str c, BaseChangeAndInduction.rk]
      have : Multiset.card (AutomorphicTensorProduct.str q) = q.2 + 1 := by simp [AutomorphicTensorProduct.str]
      rw [← this]
      have := Multiset.card_nsmul_le_sum (s := (AutomorphicTensorProduct.str q).map dm) (a := 1) (by
        intro y hy
        obtain ⟨z, hz, rfl⟩ := Multiset.mem_map.1 hy
        rw [AutomorphicTensorProduct.str_eq] at hz
        obtain ⟨i, -, rfl⟩ := LocalHarmonicAnalysis.GeometricLemma.mem_pts.1 (Multiset.mem_coe.1 hz)
        exact (LocalHarmonicAnalysis.GeometricLemma.cuspidal_unramifiedTwistClass c).pos)
      simpa using this
    have e3 : dm (qs q) ≤ (M0.map fun p => dm (qs p)).sum :=
      Multiset.le_sum_of_mem (Multiset.mem_map_of_mem (fun p => dm (qs p)) hq)
    simp only
    omega

theorem pad_loc {ι : Type} [Fintype ι] {a : ι → Cl x} (hpos : ∀ i, 0 < dm (a i)) {U : Multiset (Cl x)}
    (hU : ∑ i, supp (a i) = U) {w : ι → ℝ} {R : ℕ}
    (hM : ∀ i, ∃ M, IsUnlinkedSegmentProduct (a i) M ∧ ∀ p ∈ M, LocalHarmonicAnalysis.LinkedSegments.Cu p.1 ∧ |nx p.1 - w i| < 1 / 2 ∧ p.2 + 1 ≤ R)
    {c₀ : Cl x} {A L : ℝ} (h0 : nx c₀ = -A) (h1 : U.count c₀ = 1) (hL : 2 ≤ L) (hR : (R : ℝ) / 2 + 1 ≤ L)
    (hd : ∀ d ∈ U, d ≠ c₀ → L < |nx d + A|) (i : ι) :
    (c₀ ∈ supp (a i) → |w i + A| < 1 / 2) ∧ (|w i + A| < 1 / 2 → a i = c₀) := by
  have sub : supp (a i) ≤ U := hU ▸ Finset.single_le_sum (f := fun i => supp (a i))
    (fun j _ => Multiset.zero_le _) (Finset.mem_univ i)
  obtain ⟨M, hs, hp⟩ := hM i
  have pts : ∀ d ∈ supp (a i), ∃ p ∈ M, ∃ j : ℕ, j ≤ p.2 ∧ d = LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass p.1 (j - p.2 / 2) := by
    rw [hs.supp]; intro d hd
    obtain ⟨p, hpM, hd⟩ := Multiset.mem_bind.1 hd
    obtain ⟨j, hj, rfl⟩ := AutomorphicTensorProduct.mem_str.1 hd
    exact ⟨p, hpM, j, hj, rfl⟩
  have nxp : ∀ p ∈ M, ∀ t : ℝ, nx (LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass p.1 t) = nx p.1 + t := fun p hpM t =>
    LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add (hp p hpM).1.pos t
  constructor
  · intro hc
    obtain ⟨p, hpM, j, hj, e⟩ := pts c₀ hc
    obtain ⟨c, hw, -⟩ := hp p hpM
    have ec : nx c₀ = nx p.1 + (j - p.2 / 2) := by rw [e, nxp p hpM]
    rcases Nat.eq_zero_or_pos p.2 with k0 | k0
    · have : j = 0 := by omega
      subst this
      rw [k0] at ec; simp at ec
      rw [h0] at ec
      rw [abs_lt] at hw ⊢; constructor <;> linarith
    · exfalso
      obtain ⟨j', hj', dj⟩ : ∃ j' : ℕ, j' ≤ p.2 ∧ ((j' : ℝ) = j + 1 ∨ (j' : ℝ) = j - 1) := by
        rcases Nat.lt_or_ge j p.2 with l | l
        · exact ⟨j + 1, l, .inl (by push_cast; ring)⟩
        · exact ⟨j - 1, by omega, .inr (by rw [Nat.cast_sub (by omega)]; simp)⟩
      set d := LocalHarmonicAnalysis.GeometricLemma.unramifiedTwistClass p.1 (j' - p.2 / 2)
      have hdm : d ∈ supp (a i) := by
        rw [hs.supp]; exact Multiset.mem_bind.2 ⟨p, hpM, AutomorphicTensorProduct.mem_str.2 ⟨j', hj', rfl⟩⟩
      have nd : nx d = nx c₀ + ((j' : ℝ) - j) := by rw [nxp p hpM, ec]; ring
      have ne : d ≠ c₀ := fun e => by rw [e] at nd; rcases dj with dj | dj <;> rw [dj] at nd <;> linarith
      have := hd d (Multiset.mem_of_le sub hdm) ne
      rw [nd, h0] at this
      rcases dj with dj | dj <;> rw [dj] at this <;> norm_num at this <;> linarith
  · intro hw
    have all : ∀ d ∈ supp (a i), d = c₀ := fun d hd' => by
      by_contra ne
      obtain ⟨p, hpM, j, hj, e⟩ := pts d hd'
      obtain ⟨c, hwp, hk⟩ := hp p hpM
      have nd : nx d = nx p.1 + (j - p.2 / 2) := by rw [e, nxp p hpM]
      have := hd d (Multiset.mem_of_le sub hd') ne
      have hj' : (j : ℝ) ≤ p.2 := by exact_mod_cast hj
      have hk' : (p.2 : ℝ) + 1 ≤ R := by exact_mod_cast hk
      have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg _
      rw [abs_lt] at hwp hw
      rw [nd, lt_abs] at this
      rcases this with h | h <;> linarith
    have eq : supp (a i) = Multiset.replicate (Multiset.card (supp (a i))) c₀ :=
      Multiset.eq_replicate.2 ⟨rfl, all⟩
    have c1 : Multiset.card (supp (a i)) ≤ 1 := by
      have := Multiset.count_le_of_le c₀ sub
      rw [h1, eq, Multiset.count_replicate_self] at this
      exact this
    have c0 : Multiset.card (supp (a i)) ≠ 0 := fun e =>
      LocalHarmonicAnalysis.DescendingProductExponents.supp_ne (hpos i) (Multiset.card_eq_zero.1 e)
    have : supp (a i) = {c₀} := by
      rw [eq, show Multiset.card (supp (a i)) = 1 by omega]; rfl
    exact LocalHarmonicAnalysis.DescendingProductExponents.supp_one (hpos i) this
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {n : ℕ}

def paddedConverseDatum (φ : CD S n) (A : ℕ → ℝ) : (p : ℕ) → CD S (n + p)
  | 0 => φ
  | p + 1 => (paddedConverseDatum φ A p).add (paddingConverseDatum S (A p))

def pads (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) : Multiset (Cl (ptV k v)) :=
  (Multiset.range p).map fun j => ch (nu _ (-(A j : ℂ)))

theorem paddedConverseDatum_local_eq_add (φ : CD S n) (A : ℕ → ℝ) (p : ℕ) (v : AutomorphicTensorProduct.Pl k) : (paddedConverseDatum φ A p).D v = φ.D v + pads v A p := by
  induction p with
  | zero => simp [paddedConverseDatum, pads]
  | succ p ih =>
    simp only [paddedConverseDatum, BaseChangeAndInduction.CD.add, ih, paddingConverseDatum, pads, Multiset.range_succ, Multiset.map_cons]
    rw [add_assoc]; congr 1; rw [add_comm, Multiset.singleton_add]

theorem nice_mono_abscissa [IsCMField k] {m : ℕ} {T : AutomorphicTensorProduct.Types k (2 * m + 1)} {l : AutomorphicTensorProduct.ArithProgressionWeights k} {φ : CD T.S n} {x₀ x₁ : ℝ}
    (h : x₀ ≤ x₁) : IsNiceConverseDatum T l φ x₀ → IsNiceConverseDatum T l φ x₁ := fun ⟨g, κ, H⟩ => ⟨g, κ, fun τ z hz => by
  obtain ⟨E, d, p, f⟩ := H τ z hz
  exact ⟨E, d, p, fun P Pd ε hL s hs => f P Pd ε hL s (h.trans hs)⟩⟩

theorem nice_paddedConverseDatum [IsCMField k] (EF : BaseChangeAndInduction.EpsFin) (PN : BaseChangeAndInduction.PadNice) {m : ℕ} {T : AutomorphicTensorProduct.Types k (2 * m + 1)}
    {l : AutomorphicTensorProduct.ArithProgressionWeights k} (hU : AutomorphicTensorProduct.IsUnramifiedCMField k) (h1 : 1 ≤ m) (hp : (2 * m + 1).Prime) {φ : CD T.S n} {x₀ : ℝ}
    (h : IsNiceConverseDatum T l φ x₀) (A : ℕ → ℝ) (hA : ∀ j, 0 ≤ A j) :
    ∀ p, IsNiceConverseDatum T l (paddedConverseDatum φ A p) (|x₀| + ∑ j ∈ Finset.range p, (A j + 2))
  | 0 => nice_mono_abscissa (by simp [le_abs_self]) h
  | p + 1 => by
    have := nice_add_converseDatum EF _ _ (nice_paddedConverseDatum EF PN hU h1 hp h A hA p) (PN k m T l (A p) hU h1 hp (hA p))
    refine nice_mono_abscissa ?_ this
    rw [Finset.sum_range_succ]
    have : 0 ≤ ∑ j ∈ Finset.range p, (A j + 2) := Finset.sum_nonneg fun j _ => by linarith [hA j]
    have := abs_nonneg x₀
    have := hA p
    exact max_le (by linarith) (by linarith)

theorem paddedConverseDatum_exponent_bound {φ : CD S n} {b : ℝ} (hb : φ.Bd b) (A : ℕ → ℝ) (p : ℕ) {B : ℝ} (hB : b ≤ B)
    (hA : ∀ j < p, |A j| ≤ B) : (paddedConverseDatum φ A p).Bd B := by
  intro v hv a ha c hc
  rw [paddedConverseDatum_local_eq_add, Multiset.mem_add] at ha
  rcases ha with ha | ha
  · obtain ⟨t, ht, e⟩ := hb v hv a ha c hc
    exact ⟨t, ht.trans hB, e⟩
  · obtain ⟨j, hj, rfl⟩ := Multiset.mem_map.1 ha
    refine ⟨-(A j), ?_, ?_⟩
    · rw [abs_neg]; exact hA j (Multiset.mem_range.1 hj)
    · intro u
      rw [BaseChangeAndInduction.Bx.exponent_support_unramifiedChar hc u]
      congr 1
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)} {N : ℕ}

theorem lev_pos (l' : UnitaryConverseTheorem.Lev N) (i : Fin l'.β.r) : 0 < l'.m i :=
  Fin.pos_iff_nonempty.2 ⟨l'.e i (Classical.choice (AutomorphicRepresentationsGL.Lc.ne_B _ i))⟩

theorem lev_sum (l' : UnitaryConverseTheorem.Lev N) : ∑ i, l'.m i = N :=
  (Finset.sum_congr rfl fun i _ => by simpa using (Fintype.card_congr (l'.e i).toEquiv).symm).trans
    (LocalHarmonicAnalysis.BernsteinZelevinskyTheory.sum_card l'.β)

theorem member_cl (l' : UnitaryConverseTheorem.Lev N) (ρ : ∀ i, Cusp k (Fin (l'.m i))) (z : Fin l'.β.r → ℂ) (v : AutomorphicTensorProduct.Pl k) (i) :
    cl (x := ptV k v) ((AutomorphicRepresentationsGL.reidx (l'.e i).toEquiv ((ρ i).loc v)).tw (z i)) = tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) := by
  exact (BaseChangeAndInduction.tw_nu (x := ptV k v) (z i) (AutomorphicRepresentationsGL.reidx (l'.e i).toEquiv ((ρ i).loc v))).symm.trans
    (congrArg _ (LocalHarmonicAnalysis.ClassTwistDual.cl_rx' (x := ptV k v) _ _))

theorem dim_twist_localComponentClass (Gl : BaseChangeAndInduction.Glob) (l' : UnitaryConverseTheorem.Lev N) (ρ : ∀ i, Cusp k (Fin (l'.m i))) (z : Fin l'.β.r → ℂ)
    (v : AutomorphicTensorProduct.Pl k) (i) : dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) = l'.m i := by
  rw [BaseChangeAndInduction.rank_class_twist (BaseChangeAndInduction.nu_cont _)]; exact (Gl k _ (ρ i) v (lev_pos l' i)).2.2.2.1

variable [IsCMField k]

theorem members_supp (Gl : BaseChangeAndInduction.Glob) {n : ℕ} (φ : CD S n) {b0 : ℝ} (hb0 : ∀ v i, |cen ((pk φ v).c i)| ≤ b0)
    (l' : UnitaryConverseTheorem.Lev n) (ρ : ∀ i, Cusp k (Fin (l'.m i))) (z : Fin l'.β.r → ℂ) (v : SymplecticTransfer.Pf k S) {T}
    (hT : SymplecticTransfer.NzMap ((datum φ b0 hb0).P v) (SetLike.coe (l'.I ρ z v.1)) T) :
    (φ.D v.1).bind supp = ∑ i, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v.1)) := by
  have := (pk φ v).supp_eq (WeilDeligneTheory.F.psi_good _) (π' := fun i => AutomorphicRepresentationsGL.reidx (l'.e i).toEquiv ((ρ i).loc v.1))
    (fun i => AutomorphicRepresentationsGL.Lc.good_reidx _ (Gl k _ (ρ i) v.1 (lev_pos l' i)).1) hT
  rw [this]
  exact Finset.sum_congr rfl fun i _ => congrArg supp (member_cl l' ρ z v.1 i)
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv)
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}

theorem exponent_character_nu_neg (v : AutomorphicTensorProduct.Pl k) (A : ℝ) : nx (ch (nu (ptV k v) (-(A : ℂ)))) = -A := by
  have c := BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont (x := ptV k v) (-(A : ℂ)))
  have := AutomorphicTensorProduct.Ex.nx c.pos (BaseChangeAndInduction.Bx.exponent_support_unramifiedChar (z := -(A : ℂ)) (c := ch (nu (ptV k v) (-(A : ℂ))))
    (by rw [LocalHarmonicAnalysis.LinkedSegments.Cu.supp c]; exact Multiset.mem_singleton_self _))
  simpa using this

theorem abs_exponent_le_of_mem_support {n : ℕ} {φ : CD S n} {b : ℝ} (hb : φ.Bd b) {v : AutomorphicTensorProduct.Pl k} (hv : v ∉ S) {d : Cl (ptV k v)}
    (hd : d ∈ (φ.D v).bind supp) : |nx d| ≤ b := by
  obtain ⟨a, ha, hd⟩ := Multiset.mem_bind.1 hd
  obtain ⟨t, ht, e⟩ := hb v hv a ha d hd
  have c : LocalHarmonicAnalysis.LinkedSegments.Cu d := LocalHarmonicAnalysis.LinkedSegments.isSupercuspidalClass_of_mem_supp ((φ.gen v hv).1 a ha).1 d hd
  rwa [AutomorphicTensorProduct.Ex.nx c.pos e]

theorem pads_supp (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) : (pads v A p).bind supp = pads v A p := by
  rw [pads, Multiset.bind_map]
  conv_rhs => rw [← Multiset.bind_singleton (Multiset.range p) fun j => ch (nu (ptV k v) (-(A j : ℂ)))]
  exact Multiset.bind_congr fun j _ => LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _))

theorem pads_count (v : AutomorphicTensorProduct.Pl k) (A : ℕ → ℝ) (p : ℕ) (inj : ∀ j < p, ∀ j' < p, A j = A j' → j = j') {j : ℕ}
    (hj : j < p) : (pads v A p).count (ch (nu _ (-(A j : ℂ)))) = 1 := by
  rw [pads, Multiset.count_map_eq_count (fun j => ch (nu (ptV k v) (-(A j : ℂ)))) _ (fun a ha b hb e => by
      have := congrArg nx e
      simp only [exponent_character_nu_neg] at this
      exact inj a (Multiset.mem_range.1 ha) b (Multiset.mem_range.1 hb) (by linarith)) _ (Multiset.mem_range.2 hj)]
  exact Multiset.count_eq_one_of_mem (Multiset.nodup_range p) (Multiset.mem_range.2 hj)

theorem pad_far {n : ℕ} {φ : CD S n} {b : ℝ} (hb : φ.Bd b) {A : ℕ → ℝ} {p : ℕ} {L : ℝ} (hL : 2 ≤ L)
    (gA : ∀ j < p, b + L < A j) (gAA : ∀ j < p, ∀ j' < p, j ≠ j' → L < |A j - A j'|) {v : AutomorphicTensorProduct.Pl k} (hv : v ∉ S)
    {j : ℕ} (hj : j < p) : ((φ.D v + pads v A p).bind supp).count (ch (nu _ (-(A j : ℂ)))) = 1 ∧
      ∀ d ∈ (φ.D v + pads v A p).bind supp, d ≠ ch (nu _ (-(A j : ℂ))) → L < |nx d + A j| := by
  rw [Multiset.add_bind, pads_supp]
  have far : ∀ d ∈ (φ.D v).bind supp, L < nx d + A j := fun d hd => by
    have := abs_le.1 (abs_exponent_le_of_mem_support hb hv hd); have := gA j hj; linarith
  refine ⟨?_, fun d hd ne => ?_⟩
  · rw [Multiset.count_add, pads_count v A p (fun a ha c hc e => by_contra fun ne => by
      have := gAA a ha c hc ne; rw [e, sub_self, abs_zero] at this; linarith) hj,
      Multiset.count_eq_zero.2 fun h => by have := far _ h; rw [exponent_character_nu_neg] at this; linarith]
  · rcases Multiset.mem_add.1 hd with hd | hd
    · exact (far d hd).trans_le (le_abs_self _)
    · obtain ⟨j', hj', rfl⟩ := Multiset.mem_map.1 hd
      rw [exponent_character_nu_neg, neg_add_eq_sub]
      exact gAA j hj j' (Multiset.mem_range.1 hj') fun e => ne (by rw [e])

theorem pad_removal (Gl : BaseChangeAndInduction.Glob) (Ex : BaseChangeAndInduction.LocalExponentBounds) {n p : ℕ} {φ : CD S n} {b : ℝ} (hb : φ.Bd b) {A : ℕ → ℝ} {L : ℝ}
    (hL : 2 ≤ L) (hR : ((n + p : ℕ) : ℝ) / 2 + 1 ≤ L) (gA : ∀ j < p, b + L < A j)
    (gAA : ∀ j < p, ∀ j' < p, j ≠ j' → L < |A j - A j'|) (l' : UnitaryConverseTheorem.Lev (n + p)) (ρ : ∀ i, Cusp k (Fin (l'.m i)))
    (z : Fin l'.β.r → ℂ) (hu : ∀ i, (ρ i).Unitary)
    (hs : ∀ v ∉ S, (φ.D v + pads v A p).bind supp = ∑ i, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v))) :
    ∃ J : Finset (Fin l'.β.r), ∑ i ∈ J, l'.m i = n ∧ ∀ v ∉ S,
      (φ.D v).bind supp = ∑ i ∈ J, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧
      ∀ i ∉ J, ∃ j < p, tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) = ch (nu _ (-(A j : ℂ))) := by
  have P : ∀ v ∉ S, ∀ j < p, ∀ i, (ch (nu _ (-(A j : ℂ))) ∈ supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) →
      |(z i).re + A j| < 1 / 2) ∧ (|(z i).re + A j| < 1 / 2 → tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) = ch (nu _ (-(A j : ℂ)))) :=
    fun v hv j hj i => pad_loc (a := fun i => tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) (w := fun i => (z i).re) (R := n + p)
      (fun i => (dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ lev_pos l' i) (hs v hv).symm (fun i => by
        obtain ⟨M, h1, h2⟩ := exists_segments_twisted_localComponent Gl Ex (ρ i) (lev_pos l' i) (hu i) v (z i)
        have : l'.m i ≤ n + p := (Finset.single_le_sum (fun j _ => Nat.zero_le (l'.m j)) (Finset.mem_univ i)).trans
          (lev_sum l').le
        exact ⟨M, h1, fun q hq => ⟨(h2 q hq).1, (h2 q hq).2.1, (h2 q hq).2.2.trans this⟩⟩)
      (exponent_character_nu_neg v (A j)) (pad_far hb hL gA gAA hv hj).1 hL hR (pad_far hb hL gA gAA hv hj).2 i
  haveI : Infinite (AutomorphicTensorProduct.Pl k) := WeilDeligneTheory.A.infinite_heightOneSpectrum₂
  obtain ⟨v₁, hv₁⟩ := Infinite.exists_notMem_finset S
  have ex : ∀ j : Fin p, ∃ i, |(z i).re + A j| < 1 / 2 := fun j => by
    have m : ch (nu _ (-(A j : ℂ))) ∈ (φ.D v₁ + pads v₁ A p).bind supp :=
      Multiset.one_le_count_iff_mem.1 (pad_far hb hL gA gAA hv₁ j.2).1.ge
    rw [hs v₁ hv₁, Multiset.mem_sum] at m
    obtain ⟨i, -, m⟩ := m
    exact ⟨i, (P v₁ hv₁ j j.2 i).1 m⟩
  choose ij hij using ex
  have inj : Function.Injective ij := fun j j' e => by_contra fun ne => by
    have h1 := abs_lt.1 (hij j)
    have h2 := abs_lt.1 (hij j')
    have h3 := gAA j j.2 j' j'.2 fun e => ne (Fin.ext e)
    rw [e] at h1
    have : |A j - A j'| < 1 := abs_lt.2 ⟨by linarith, by linarith⟩
    linarith
  have pd : ∀ v ∉ S, ∀ j : Fin p, tw (nu _ (z (ij j))) (AutomorphicTensorProduct.localComponentClass (ρ (ij j)) v) = ch (nu _ (-(A j : ℂ))) :=
    fun v hv j => (P v hv j j.2 _).2 (hij j)
  have split : ∀ {M : Type 1} [AddCommMonoid M] (F : Fin l'.β.r → M),
      ∑ i ∈ Finset.univ \ Finset.univ.image ij, F i + ∑ j, F (ij j) = ∑ i, F i := fun F => by
    rw [← Finset.sum_image (f := F) fun a _ b _ e => inj e, Finset.sum_sdiff (Finset.subset_univ _)]
  refine ⟨Finset.univ \ Finset.univ.image ij, ?_, fun v hv => ⟨?_, fun i hi => ?_⟩⟩
  · have h1 : ∑ i ∈ Finset.univ \ Finset.univ.image ij, l'.m i + ∑ j, l'.m (ij j) = ∑ i, l'.m i := by
      rw [← Finset.sum_image (f := l'.m) fun a _ b _ e => inj e, Finset.sum_sdiff (Finset.subset_univ _)]
    have h2 : ∀ j, l'.m (ij j) = 1 := fun j => by
      rw [← dim_twist_localComponentClass Gl l' ρ z v₁, pd v₁ hv₁, BaseChangeAndInduction.dim_charClass (BaseChangeAndInduction.nu_cont _)]
    rw [lev_sum] at h1
    simp only [h2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h1
    omega
  · have h1 := split fun i => supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v))
    have h2 : ∑ j : Fin p, supp (tw (nu _ (z (ij j))) (AutomorphicTensorProduct.localComponentClass (ρ (ij j)) v)) = pads v A p := by
      rw [Finset.sum_congr rfl fun j _ => (congrArg supp (pd v hv j)).trans (LocalHarmonicAnalysis.LinkedSegments.Cu.supp (BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _))),
        Fin.sum_univ_eq_sum_range (fun j => ({ch (nu (ptV k v) (-(A j : ℂ)))} : Multiset _)) p, pads,
        ← Multiset.bind_singleton]
      rfl
    rw [h2, ← hs v hv, Multiset.add_bind, pads_supp] at h1
    exact (add_right_cancel h1).symm
  · obtain ⟨j, rfl⟩ : ∃ j, ij j = i := by simpa using hi
    exact ⟨j, j.2, pd v hv j⟩
end BaseChangeAndInduction.Cv
end
end
section
open NumberField Filter Matrix
noncomputable section
open scoped Classical
namespace BaseChangeAndInduction.Cv
open AutomorphicRepresentationsGL WeilDeligneTheory
open AutomorphicComparison (Rp GLv ParabolicInducedSpace)
open LocalHarmonicAnalysis.LinkedSegments (Cl cl supp dm IsGenericClass Cu Dat)
open LocalHarmonicAnalysis.GeometricLemma (nx)
open AutomorphicTensorProduct (ψv IsUnlinkedSegmentProduct str)
section loc
variable {x : Pt} {ψ : AddChar x.K Circle}
theorem exists_neighbour_in_string {r : Cl x × ℕ} (h : Cu r.1) {c e : Cl x} (hc : c ∈ str r) (he : e ∈ str r) (ne : e ≠ c) :
    ∃ d ∈ str r, |nx d - nx c| = 1 := by
  obtain ⟨j, hj, rfl⟩ := AutomorphicTensorProduct.mem_str.1 hc
  obtain ⟨i, hi, rfl⟩ := AutomorphicTensorProduct.mem_str.1 he
  have ij : i ≠ j := fun e => ne (by rw [e])
  rcases Nat.lt_or_ge j r.2 with l | l
  · refine ⟨_, AutomorphicTensorProduct.mem_str.2 ⟨j + 1, l, rfl⟩, ?_⟩
    rw [LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add h.pos, LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add h.pos]; push_cast; ring_nf; simp
  · refine ⟨_, AutomorphicTensorProduct.mem_str.2 ⟨j - 1, by omega, rfl⟩, ?_⟩
    rw [LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add h.pos, LocalHarmonicAnalysis.GeometricLemma.nx_twc_eq_add h.pos, Nat.cast_sub (by omega)]; push_cast; ring_nf; simp
theorem str_zero {c : Cl x} (h : Cu c) : str (c, 0) = {c} := by
  rw [← AutomorphicTensorProduct.supp_qs_eq_str (p := (c, 0)) h, AutomorphicTensorProduct.segmentClass_zero h, h.supp]
theorem not_linked_of_exponent_dist_gt_one {c : Cl x} (h : Cu c) {q : Cl x × ℕ} (far : ∀ d ∈ str q, d ≠ c → 1 < |nx d - nx c|) :
    ¬ AutomorphicTensorProduct.LinkedSegments₂ (c, 0) q ∧ ¬ AutomorphicTensorProduct.LinkedSegments₂ q (c, 0) := by
  have key : ¬ str q ⊆ str (c, 0) → ∀ r : Cl x × ℕ, Cu r.1 → (∀ d, d ∈ str r ↔ d ∈ str (c, 0) ∨ d ∈ str q) → False := by
    rw [str_zero h]
    intro n r cr hr
    obtain ⟨e, he, ne⟩ : ∃ e ∈ str q, e ≠ c := by
      by_contra a; push Not at a
      exact n fun e he => Multiset.mem_singleton.2 (a e he)
    obtain ⟨d, hd, e1⟩ := exists_neighbour_in_string cr ((hr c).2 (.inl (Multiset.mem_singleton_self _))) ((hr e).2 (.inr he)) ne
    have dc : d ≠ c := fun e => by rw [e] at e1; simp at e1
    rcases (hr d).1 hd with m | m
    · exact dc (Multiset.mem_singleton.1 m)
    · exact (far d m dc).ne' e1
  exact ⟨fun ⟨_, b, r, cr, hr⟩ => key b r cr hr, fun ⟨a, _, r, cr, hr⟩ => key a r cr fun d => (hr d).trans or_comm⟩
theorem irr_members (G : GoodPsi x ψ) {n : ℕ} {β : SymplecticTransfer.Blocks n} {π : ∀ i, Rp (GLv (β.B i) x.v)} {z : Fin β.r → ℂ}
    {a : Fin β.r → Cl x} (gd : ∀ i, (π i).Good) (e : ∀ i, cl ((π i).tw (z i)) = a i) (gn : ∀ i, 0 < dm (a i) ∧ IsGenericClass ψ (a i))
    (h : ∀ i, (∃ M, IsUnlinkedSegmentProduct (a i) M ∧ AutomorphicTensorProduct.Sm M) ∨
      (Cu (a i) ∧ ∀ i', ∀ d ∈ supp (a i'), d ≠ a i → 1 < |nx d - nx (a i)|)) : IrrFn (ParabolicInducedSpace β π z) := by
  have d : Dat β (fun i => (π i).tw (z i)) (List.ofFn a) := ⟨fun i => AutomorphicRepresentationsGL.Lc.good_tw (gd i) _, congrArg _ (funext e)⟩
  have g : AutomorphicTensorProduct.AllClassesGenericPosDim ψ (List.ofFn a : Multiset (Cl x)) := fun b hb => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 hb); exact gn i
  obtain ⟨F, hF⟩ := AutomorphicTensorProduct.exists_fun_isUnlinkedSegmentProduct G g
  have hF' : ∀ i, IsUnlinkedSegmentProduct (a i) (F (a i)) := fun i => hF _ (Multiset.mem_coe.2 (List.mem_ofFn.2 ⟨i, rfl⟩))
  have pad : ∀ i, Cu (a i) → ∀ p ∈ F (a i), p = (a i, 0) := fun i c p hp => by
    have s := AutomorphicTensorProduct.isUnlinkedSegmentProduct_qs_singleton (p := (a i, 0)) c
    rw [AutomorphicTensorProduct.segmentClass_zero c] at s
    rwa [s.uniq (hF' i), Multiset.mem_singleton] at hp
  have sub : ∀ i, ∀ q ∈ F (a i), ∀ d ∈ str q, d ∈ supp (a i) := fun i q hq d hd => by
    rw [(hF' i).supp]; exact Multiset.mem_bind.2 ⟨q, hq, hd⟩
  have u : AutomorphicTensorProduct.IsUnlinked ((List.ofFn a : Multiset (Cl x)).bind F) := fun p hp q hq => by
    obtain ⟨_, m, hp⟩ := Multiset.mem_bind.1 hp
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 m)
    obtain ⟨_, m', hq⟩ := Multiset.mem_bind.1 hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.1 (Multiset.mem_coe.1 m')
    rcases h i with ⟨M, s, sm⟩ | ⟨c, far⟩
    · rcases h j with ⟨M', s', sm'⟩ | ⟨c, far⟩
      · rw [s.uniq (hF' i)] at hp
        rw [s'.uniq (hF' j)] at hq
        obtain ⟨c1, l1⟩ := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm p hp
        obtain ⟨c2, l2⟩ := AutomorphicTensorProduct.small_iff_abs_exponent_lt_half.1 sm' q hq
        rw [abs_lt] at l1 l2
        exact AutomorphicTensorProduct.not_linked_of_abs_centre_sub_lt_one c1 c2 (abs_lt.2 ⟨by linarith, by linarith⟩)
      · rw [pad j c q hq]; exact (not_linked_of_exponent_dist_gt_one c fun d hd => far i d (sub i p hp d hd)).2
    · rw [pad i c p hp]; exact (not_linked_of_exponent_dist_gt_one c fun d hd => far j d (sub j q hq d hd)).1
  have := LocalHarmonicAnalysis.BernsteinZelevinskyTheory.irr_fn.2 (AutomorphicTensorProduct.irreducible_list_of_irreducible_multiset G g ((AutomorphicTensorProduct.irrM_iff_unlinked_bind G g hF).2 u) n β _ d)
  rwa [AutomorphicRepresentationsGL.Lc.induced_twist_zero_eq] at this
end loc
variable {k : CharactersWithLocalConditions.Fld} [NumberField k] {S : Finset (AutomorphicTensorProduct.Pl k)}
theorem concl_of (Gl : BaseChangeAndInduction.Glob) (Ex : BaseChangeAndInduction.LocalExponentBounds) {n p : ℕ} (hn : 1 ≤ n) {φ : CD S n} {b : ℝ} (hb : φ.Bd b) {A : ℕ → ℝ}
    {L : ℝ} (hL : 2 ≤ L) (hR : ((n + p : ℕ) : ℝ) / 2 + 1 ≤ L) (gA : ∀ j < p, b + L < A j)
    (gAA : ∀ j < p, ∀ j' < p, j ≠ j' → L < |A j - A j'|) [IsCMField k] {b0 : ℝ}
    (hb0 : ∀ v i, |cen ((pk (paddedConverseDatum φ A p) v).c i)| ≤ b0) (C : UnitaryConverseTheorem.Concl (datum (paddedConverseDatum φ A p) b0 hb0).P) :
    ∃ B : AutomorphicTensorProduct.Isob k, AutomorphicTensorProduct.rank B = n ∧ φ.Concl B := by
  obtain ⟨l', ρ, z, hu, hT⟩ := C
  have hs : ∀ v ∉ S, (φ.D v + pads v A p).bind supp = ∑ i, supp (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun v hv => by
    obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    rw [← paddedConverseDatum_local_eq_add]; exact members_supp Gl _ hb0 l' ρ z ⟨v, hv⟩ h
  obtain ⟨J, rk, hJ⟩ := pad_removal Gl Ex hb hL hR gA gAA l' ρ z hu hs
  have ps := lev_pos l'
  have tc : ∀ v i, AutomorphicTensorProduct.localComponentClass ((ρ i).twAbs (z i)) v = tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v) := fun v i =>
    (Gl k _ (ρ i) v (ps i)).2.2.2.2.2.2.1 (z i)
  refine ⟨J.val.map fun i => AutomorphicTensorProduct.cf ((ρ i).twAbs (z i)) (ps i), ?_, fun v hv => ⟨?_, fun un => ?_, fun un => ?_⟩⟩
  · rw [AutomorphicTensorProduct.rank, Multiset.map_map]; exact rk
  · rw [AutomorphicTensorProduct.isobaricSupport, Multiset.bind_map, (hJ v hv).1]
    exact Finset.sum_congr rfl fun i _ => congrArg supp (tc v i)
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    intro π hπ
    obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hπ
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have U := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).unr G fun a ha => by
      rw [paddedConverseDatum_local_eq_add, Multiset.mem_add] at ha
      exact ha.elim (un a) fun ha => let ⟨j, _, e⟩ := Multiset.mem_map.1 ha; ⟨_, e.symm⟩
    have s := spherical_of_nonzero_whittaker_map (x := ptV k v) G _ _ U (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).anti h i
    have s' := AutomorphicRepresentationsGL.Lc.sph_tw (x := ptV k v) ((AutomorphicRepresentationsGL.Red.sph_reidx (x := ptV k v) _).1 s) (z i)
    exact AutomorphicRepresentationsGL.Red.sph_iso (x := ptV k v) (LocalHarmonicAnalysis.LinkedSegments.iso_of_class_eq₂ (x := ptV k v) (AutomorphicRepresentationsGL.Lc.good_tw (Gl k _ (ρ i) v (ps i)).1 _)
      (Gl k _ ((ρ i).twAbs (z i)) v (ps i)).1 ((tc v i).trans (BaseChangeAndInduction.tw_nu (x := ptV k v) _ _)).symm) s'
  · obtain ⟨T, h⟩ := hT ⟨v, hv⟩
    have G : GoodPsi (ptV k v) (ψv v) := WeilDeligneTheory.F.psi_good _
    have gd := fun i => AutomorphicRepresentationsGL.Lc.good_reidx (l'.e i).toEquiv (Gl k _ (ρ i) v (ps i)).1
    have gn : ∀ i, 0 < dm (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) ∧ IsGenericClass (ψv v) (tw (nu _ (z i)) (AutomorphicTensorProduct.localComponentClass (ρ i) v)) := fun i =>
      ⟨(dim_twist_localComponentClass Gl l' ρ z v i).symm ▸ ps i, (Gl k _ (ρ i) v (ps i)).2.2.2.2.1.tw (BaseChangeAndInduction.nu_cont _)⟩
    have irr := irr_members (x := ptV k v) G gd (member_cl l' ρ z v) gn fun i => by
      by_cases hi : i ∈ J
      · left; rw [← tc]
        exact AutomorphicTensorProduct.unitaryCuspSmallCentres_of_global Gl Ex k (AutomorphicTensorProduct.cf _ (ps i)) v (un _ (Multiset.mem_map_of_mem _ hi))
      · obtain ⟨j, hj, e⟩ := (hJ v hv).2 i hi
        rw [e]
        refine .inr ⟨BaseChangeAndInduction.cuspidal_charClass (BaseChangeAndInduction.nu_cont _), fun i' d hd ne => ?_⟩
        have := (pad_far hb hL gA gAA hv hj).2 d (by rw [hs v hv]; exact Multiset.mem_sum.2 ⟨i', Finset.mem_univ _, hd⟩) ne
        rw [exponent_character_nu_neg, sub_neg_eq_add]; linarith
    have := (pk (paddedConverseDatum φ A p) ⟨v, hv⟩).irrM G (by omega) gd (fun i => (member_cl l' ρ z v i).symm ▸ (gn i).2) irr h
    exact AutomorphicTensorProduct.irreducible_multiset_mono G ((paddedConverseDatum φ A p).gen v hv).1 this (by rw [paddedConverseDatum_local_eq_add]; exact Multiset.le_add_right _ _)
end BaseChangeAndInduction.Cv
end
end
