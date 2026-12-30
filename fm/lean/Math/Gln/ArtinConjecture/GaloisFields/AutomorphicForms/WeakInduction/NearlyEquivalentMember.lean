import Gln.ArtinConjecture.GaloisFields.AutomorphicForms.WeakInduction.Density
set_option autoImplicit false
open NumberField IsDedekindDomain Filter Topology
open scoped Classical
noncomputable section
namespace ArtinGaloisProofs.e_core
open ArtinGalois.Pair ArtinGalois.BaseChangeIntermediate ArtinGalois.InducedConverseTheorem ArtinGaloisProofs.e_adj ArtinGaloisProofs.PointSequence ArtinGalois.Aut

section pprime
variable {k : Type} [Field k] [NumberField k]

theorem ip_dL_right_eq_sum (hO : Orth) {L : List (RamanujanSelberg.Form k)} (h : AllSpherical L) {b : Dat k} (hb : HasFiniteNorm b) :
    ip b (dL L) = (L.map fun f => ip b (cuspFormDatum f)).sum := by
  rw [datumInner_conj_symm (finN_dL hO h) hb, ip_dL_left_eq_sum hO h hb]
  induction L with
  | nil => simp
  | cons f L ih =>
    have h' : AllSpherical L := fun g hg => h g (List.mem_cons_of_mem _ hg)
    simp only [List.map_cons, List.sum_cons, star_add]
    rw [ih h', ← datumInner_conj_symm (finiteNorm_formDatum hO (h f (List.mem_cons_self ..))) hb]

theorem ip_dL_datF_eq_sum_ite_near (hO : Orth) {L : List (RamanujanSelberg.Form k)} (h : AllSpherical L) {π : RamanujanSelberg.Form k} (hπ : Sph π.φ) :
    ip (dL L) (cuspFormDatum π) = (L.map fun f => if Near f π then (1 : ℂ) else 0).sum := by
  rw [ip_dL_left_eq_sum hO h (finiteNorm_formDatum hO hπ)]
  congr 1
  exact List.map_congr_left fun f hf => ip_datF_eq_ite_near_of_orth hO (h f hf) hπ

theorem near_sum_congr (L : List (RamanujanSelberg.Form k)) {π π' : RamanujanSelberg.Form k} (hn : Near π π') :
    (L.map fun f => if Near f π then (1 : ℂ) else 0).sum = (L.map fun f => if Near f π' then (1 : ℂ) else 0).sum := by
  congr 1
  refine List.map_congr_left fun f _ => ?_
  have : Near f π ↔ Near f π' := ⟨fun h => near_trans h hn, fun h => near_trans h (near_symm hn)⟩
  simp only [this]

theorem re_sum_indicator_near_nonneg (L : List (RamanujanSelberg.Form k)) (π : RamanujanSelberg.Form k) :
    0 ≤ ((L.map fun f => if Near f π then (1 : ℂ) else 0).sum).re := by
  induction L with
  | nil => simp
  | cons f L ih => simp only [List.map_cons, List.sum_cons, Complex.add_re]; split_ifs <;> simp <;> linarith

def NN (L : List (RamanujanSelberg.Form k)) : Prop := L.Pairwise fun q q' => ¬ Near q q'

theorem ip_dL_self_eq_length (hO : Orth) {L : List (RamanujanSelberg.Form k)} (h : AllSpherical L) (hp : NN L) :
    ip (dL L) (dL L) = L.length := by
  induction L with
  | nil => simp [listDatum_nil, dataInner_zero_left fin_zero]
  | cons q L ih =>
    have h' : AllSpherical L := fun g hg => h g (List.mem_cons_of_mem _ hg)
    have hq := h q (List.mem_cons_self ..)
    obtain ⟨hqL, hp'⟩ := List.pairwise_cons.1 hp
    have hqf := finiteNorm_formDatum hO hq
    have hLf := finN_dL hO h'
    have z1 : ip (dL L) (cuspFormDatum q) = 0 := by
      rw [ip_dL_datF_eq_sum_ite_near hO h' hq]
      exact List.sum_eq_zero fun x hx => by
        obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
        rw [if_neg fun hn => hqL f hf (near_symm hn)]
    have z2 : ip (cuspFormDatum q) (dL L) = 0 := by rw [datumInner_conj_symm hLf hqf, z1, star_zero]
    rw [listDatum_cons, datumInner_add_left hqf hLf (fin_add hqf hLf), dataInner_add_right hqf hqf hLf, dataInner_add_right hLf hqf hLf, z1, z2,
      ih h' hp', ip_datF_eq_ite_near_of_orth hO hq hq, if_pos (show Near q q from ae_refl _)]
    simp; ring

theorem pick (L : List (RamanujanSelberg.Form k)) (hp : NN L) (g : RamanujanSelberg.Form k → ℂ) {π q₀ : RamanujanSelberg.Form k} (hq₀ : q₀ ∈ L)
    (hn : Near q₀ π) : (L.map fun q => if Near q π then g q else 0).sum = g q₀ := by
  induction L with
  | nil => simp at hq₀
  | cons q L ih =>
    obtain ⟨hqL, hp'⟩ := List.pairwise_cons.1 hp
    simp only [List.map_cons, List.sum_cons]
    rcases List.mem_cons.1 hq₀ with rfl | hq₀'
    · rw [if_pos hn]
      have : (L.map fun q => if Near q π then g q else 0).sum = 0 :=
        List.sum_eq_zero fun x hx => by
          obtain ⟨f, hf, rfl⟩ := List.mem_map.1 hx
          rw [if_neg fun h2 => hqL f hf (near_trans hn (near_symm h2))]
      rw [this, add_zero]
    · rw [if_neg fun h2 => hqL q₀ hq₀' (near_trans h2 (near_symm hn)), zero_add, ih hp' hq₀']

end pprime
end ArtinGaloisProofs.e_core
